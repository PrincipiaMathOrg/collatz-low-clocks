import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 23 L: 1796 of 32315 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow1Depth23L
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 5142079 (mod 8388608): B = 5923675090 (mod 9663676416), clock 30, endpoint 712447211 + 1162261467 z. -/
def route0 : Chain :=
  ⟨⟨5923675090, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5923675090 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 5142191 (mod 8388608): B = 5923804114 (mod 9663676416), clock 30, endpoint 79162526 + 129140163 z. -/
def route1 : Chain :=
  ⟨⟨5923804114, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5923804114 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 5142264 (mod 8388608): B = 5923888210 (mod 9663676416), clock 30, endpoint 712472843 + 1162261467 z. -/
def route2 : Chain :=
  ⟨⟨5923888210, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5923888210 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 5142395 (mod 8388608): B = 5924039122 (mod 9663676416), clock 30, endpoint 79165667 + 129140163 z. -/
def route3 : Chain :=
  ⟨⟨5924039122, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5924039122 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 5142470 (mod 8388608): B = 5924125522 (mod 9663676416), clock 30, endpoint 237500462 + 387420489 z. -/
def route4 : Chain :=
  ⟨⟨5924125522, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5924125522 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 5142512 (mod 8388608): B = 5924173906 (mod 9663676416), clock 30, endpoint 712507205 + 1162261467 z. -/
def route5 : Chain :=
  ⟨⟨5924173906, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5924173906 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 5142535 (mod 8388608): B = 5924200402 (mod 9663676416), clock 30, endpoint 712510391 + 1162261467 z. -/
def route6 : Chain :=
  ⟨⟨5924200402, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5924200402 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 5142850 (mod 8388608): B = 5924563282 (mod 9663676416), clock 30, endpoint 237518012 + 387420489 z. -/
def route7 : Chain :=
  ⟨⟨5924563282, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5924563282 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 5142854 (mod 8388608): B = 5924567890 (mod 9663676416), clock 30, endpoint 712554590 + 1162261467 z. -/
def route8 : Chain :=
  ⟨⟨5924567890, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5924567890 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 5143860 (mod 8388608): B = 5925726802 (mod 9663676416), clock 30, endpoint 712693973 + 1162261467 z. -/
def route9 : Chain :=
  ⟨⟨5925726802, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5925726802 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 5143975 (mod 8388608): B = 5925859282 (mod 9663676416), clock 30, endpoint 237569969 + 387420489 z. -/
def route10 : Chain :=
  ⟨⟨5925859282, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5925859282 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 5144191 (mod 8388608): B = 5926108114 (mod 9663676416), clock 30, endpoint 712739837 + 1162261467 z. -/
def route11 : Chain :=
  ⟨⟨5926108114, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5926108114 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 5144440 (mod 8388608): B = 5926394962 (mod 9663676416), clock 30, endpoint 79197149 + 129140163 z. -/
def route12 : Chain :=
  ⟨⟨5926394962, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5926394962 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 5144446 (mod 8388608): B = 5926401874 (mod 9663676416), clock 30, endpoint 237591722 + 387420489 z. -/
def route13 : Chain :=
  ⟨⟨5926401874, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5926401874 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 5144942 (mod 8388608): B = 5926973266 (mod 9663676416), clock 30, endpoint 712843886 + 1162261467 z. -/
def route14 : Chain :=
  ⟨⟨5926973266, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5926973266 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 5145438 (mod 8388608): B = 5927544658 (mod 9663676416), clock 30, endpoint 712912610 + 1162261467 z. -/
def route15 : Chain :=
  ⟨⟨5927544658, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5927544658 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 5146210 (mod 8388608): B = 5928434002 (mod 9663676416), clock 30, endpoint 2139058712 + 3486784401 z. -/
def route16 : Chain :=
  ⟨⟨5928434002, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5928434002 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 5146250 (mod 8388608): B = 5928480082 (mod 9663676416), clock 30, endpoint 79225013 + 129140163 z. -/
def route17 : Chain :=
  ⟨⟨5928480082, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5928480082 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 5146630 (mod 8388608): B = 5928917842 (mod 9663676416), clock 30, endpoint 79230863 + 129140163 z. -/
def route18 : Chain :=
  ⟨⟨5928917842, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5928917842 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 5147375 (mod 8388608): B = 5929776082 (mod 9663676416), clock 30, endpoint 26414111 + 43046721 z. -/
def route19 : Chain :=
  ⟨⟨5929776082, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5929776082 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 5148877 (mod 8388608): B = 5931506386 (mod 9663676416), clock 30, endpoint 237796364 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨5931506386, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5931506386 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 5149143 (mod 8388608): B = 5931812818 (mod 9663676416), clock 30, endpoint 237808649 + 387420489 z. -/
def route21 : Chain :=
  ⟨⟨5931812818, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5931812818 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 5149193 (mod 8388608): B = 5931870418 (mod 9663676416), clock 30, endpoint 713432873 + 1162261467 z. -/
def route22 : Chain :=
  ⟨⟨5931870418, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5931870418 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 5149607 (mod 8388608): B = 5932347346 (mod 9663676416), clock 30, endpoint 237830078 + 387420489 z. -/
def route23 : Chain :=
  ⟨⟨5932347346, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5932347346 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 5149822 (mod 8388608): B = 5932595026 (mod 9663676416), clock 30, endpoint 79280003 + 129140163 z. -/
def route24 : Chain :=
  ⟨⟨5932595026, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5932595026 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 5149934 (mod 8388608): B = 5932724050 (mod 9663676416), clock 30, endpoint 2140606622 + 3486784401 z. -/
def route25 : Chain :=
  ⟨⟨5932724050, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5932724050 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 5150131 (mod 8388608): B = 5932950994 (mod 9663676416), clock 30, endpoint 237854279 + 387420489 z. -/
def route26 : Chain :=
  ⟨⟨5932950994, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5932950994 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 5150143 (mod 8388608): B = 5932964818 (mod 9663676416), clock 30, endpoint 713564498 + 1162261467 z. -/
def route27 : Chain :=
  ⟨⟨5932964818, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5932964818 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 5150257 (mod 8388608): B = 5933096146 (mod 9663676416), clock 30, endpoint 713580293 + 1162261467 z. -/
def route28 : Chain :=
  ⟨⟨5933096146, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5933096146 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 5150367 (mod 8388608): B = 5933222866 (mod 9663676416), clock 30, endpoint 237865178 + 387420489 z. -/
def route29 : Chain :=
  ⟨⟨5933222866, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5933222866 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 5150453 (mod 8388608): B = 5933321938 (mod 9663676416), clock 30, endpoint 26429906 + 43046721 z. -/
def route30 : Chain :=
  ⟨⟨5933321938, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5933321938 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 5150681 (mod 8388608): B = 5933584594 (mod 9663676416), clock 30, endpoint 26431076 + 43046721 z. -/
def route31 : Chain :=
  ⟨⟨5933584594, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5933584594 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 5150931 (mod 8388608): B = 5933872594 (mod 9663676416), clock 30, endpoint 79297076 + 129140163 z. -/
def route32 : Chain :=
  ⟨⟨5933872594, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5933872594 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 5151279 (mod 8388608): B = 5934273490 (mod 9663676416), clock 30, endpoint 237907298 + 387420489 z. -/
def route33 : Chain :=
  ⟨⟨5934273490, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5934273490 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 5151479 (mod 8388608): B = 5934503890 (mod 9663676416), clock 30, endpoint 26435171 + 43046721 z. -/
def route34 : Chain :=
  ⟨⟨5934503890, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5934503890 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 5151501 (mod 8388608): B = 5934529234 (mod 9663676416), clock 30, endpoint 79305851 + 129140163 z. -/
def route35 : Chain :=
  ⟨⟨5934529234, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5934529234 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 5151727 (mod 8388608): B = 5934789586 (mod 9663676416), clock 30, endpoint 237927989 + 387420489 z. -/
def route36 : Chain :=
  ⟨⟨5934789586, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5934789586 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 5151796 (mod 8388608): B = 5934869074 (mod 9663676416), clock 30, endpoint 237931175 + 387420489 z. -/
def route37 : Chain :=
  ⟨⟨5934869074, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5934869074 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 5151838 (mod 8388608): B = 5934917458 (mod 9663676416), clock 30, endpoint 713799344 + 1162261467 z. -/
def route38 : Chain :=
  ⟨⟨5934917458, 9663676416⟩, 30, [], 30⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5934917458 9663676416 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 5151957 (mod 8388608): B = 5935054546 (mod 9663676416), clock 30, endpoint 79312871 + 129140163 z. -/
def route39 : Chain :=
  ⟨⟨5935054546, 9663676416⟩, 30, [], 30⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5935054546 9663676416 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 5152066 (mod 8388608): B = 5935180114 (mod 9663676416), clock 30, endpoint 713830934 + 1162261467 z. -/
def route40 : Chain :=
  ⟨⟨5935180114, 9663676416⟩, 30, [], 30⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5935180114 9663676416 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 5152171 (mod 8388608): B = 5935301074 (mod 9663676416), clock 30, endpoint 79316165 + 129140163 z. -/
def route41 : Chain :=
  ⟨⟨5935301074, 9663676416⟩, 30, [], 30⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5935301074 9663676416 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 5152241 (mod 8388608): B = 5935381714 (mod 9663676416), clock 30, endpoint 713855180 + 1162261467 z. -/
def route42 : Chain :=
  ⟨⟨5935381714, 9663676416⟩, 30, [], 30⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5935381714 9663676416 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 5152875 (mod 8388608): B = 5936112082 (mod 9663676416), clock 30, endpoint 26442335 + 43046721 z. -/
def route43 : Chain :=
  ⟨⟨5936112082, 9663676416⟩, 30, [], 30⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5936112082 9663676416 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 5153255 (mod 8388608): B = 5936549842 (mod 9663676416), clock 30, endpoint 237998558 + 387420489 z. -/
def route44 : Chain :=
  ⟨⟨5936549842, 9663676416⟩, 30, [], 30⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5936549842 9663676416 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 5153463 (mod 8388608): B = 5936789458 (mod 9663676416), clock 30, endpoint 79336055 + 129140163 z. -/
def route45 : Chain :=
  ⟨⟨5936789458, 9663676416⟩, 30, [], 30⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5936789458 9663676416 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 5153713 (mod 8388608): B = 5937077458 (mod 9663676416), clock 30, endpoint 714059129 + 1162261467 z. -/
def route46 : Chain :=
  ⟨⟨5937077458, 9663676416⟩, 30, [], 30⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5937077458 9663676416 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 5154147 (mod 8388608): B = 5937577426 (mod 9663676416), clock 30, endpoint 79346585 + 129140163 z. -/
def route47 : Chain :=
  ⟨⟨5937577426, 9663676416⟩, 30, [], 30⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5937577426 9663676416 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 5154565 (mod 8388608): B = 5938058962 (mod 9663676416), clock 30, endpoint 79353020 + 129140163 z. -/
def route48 : Chain :=
  ⟨⟨5938058962, 9663676416⟩, 30, [], 30⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5938058962 9663676416 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 5155173 (mod 8388608): B = 5938759378 (mod 9663676416), clock 30, endpoint 79362380 + 129140163 z. -/
def route49 : Chain :=
  ⟨⟨5938759378, 9663676416⟩, 30, [], 30⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5938759378 9663676416 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 5155216 (mod 8388608): B = 5938808914 (mod 9663676416), clock 30, endpoint 238089125 + 387420489 z. -/
def route50 : Chain :=
  ⟨⟨5938808914, 9663676416⟩, 30, [], 30⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5938808914 9663676416 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 5155475 (mod 8388608): B = 5939107282 (mod 9663676416), clock 30, endpoint 2142909776 + 3486784401 z. -/
def route51 : Chain :=
  ⟨⟨5939107282, 9663676416⟩, 30, [], 30⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5939107282 9663676416 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 5155634 (mod 8388608): B = 5939290450 (mod 9663676416), clock 30, endpoint 238108430 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨5939290450, 9663676416⟩, 30, [], 30⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5939290450 9663676416 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 5155641 (mod 8388608): B = 5939298514 (mod 9663676416), clock 30, endpoint 238108754 + 387420489 z. -/
def route53 : Chain :=
  ⟨⟨5939298514, 9663676416⟩, 30, [], 30⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5939298514 9663676416 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 5156554 (mod 8388608): B = 5940350290 (mod 9663676416), clock 30, endpoint 238150919 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨5940350290, 9663676416⟩, 30, [], 30⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5940350290 9663676416 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 5156862 (mod 8388608): B = 5940705106 (mod 9663676416), clock 30, endpoint 714495431 + 1162261467 z. -/
def route55 : Chain :=
  ⟨⟨5940705106, 9663676416⟩, 30, [], 30⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5940705106 9663676416 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 5156896 (mod 8388608): B = 5940744274 (mod 9663676416), clock 30, endpoint 238166714 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨5940744274, 9663676416⟩, 30, [], 30⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5940744274 9663676416 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 5156973 (mod 8388608): B = 5940832978 (mod 9663676416), clock 30, endpoint 79390091 + 129140163 z. -/
def route57 : Chain :=
  ⟨⟨5940832978, 9663676416⟩, 30, [], 30⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5940832978 9663676416 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 5157293 (mod 8388608): B = 5941201618 (mod 9663676416), clock 30, endpoint 26465006 + 43046721 z. -/
def route58 : Chain :=
  ⟨⟨5941201618, 9663676416⟩, 30, [], 30⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5941201618 9663676416 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 5157298 (mod 8388608): B = 5941207378 (mod 9663676416), clock 30, endpoint 714555839 + 1162261467 z. -/
def route59 : Chain :=
  ⟨⟨5941207378, 9663676416⟩, 30, [], 30⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5941207378 9663676416 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 5157464 (mod 8388608): B = 5941398610 (mod 9663676416), clock 30, endpoint 2143736516 + 3486784401 z. -/
def route60 : Chain :=
  ⟨⟨5941398610, 9663676416⟩, 30, [], 30⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5941398610 9663676416 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 5157640 (mod 8388608): B = 5941601362 (mod 9663676416), clock 30, endpoint 714603224 + 1162261467 z. -/
def route61 : Chain :=
  ⟨⟨5941601362, 9663676416⟩, 30, [], 30⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5941601362 9663676416 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 5158064 (mod 8388608): B = 5942089810 (mod 9663676416), clock 30, endpoint 238220657 + 387420489 z. -/
def route62 : Chain :=
  ⟨⟨5942089810, 9663676416⟩, 30, [], 30⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5942089810 9663676416 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 5158530 (mod 8388608): B = 5942626642 (mod 9663676416), clock 30, endpoint 238242179 + 387420489 z. -/
def route63 : Chain :=
  ⟨⟨5942626642, 9663676416⟩, 30, [], 30⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5942626642 9663676416 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 5158661 (mod 8388608): B = 5942777554 (mod 9663676416), clock 30, endpoint 26472026 + 43046721 z. -/
def route64 : Chain :=
  ⟨⟨5942777554, 9663676416⟩, 30, [], 30⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5942777554 9663676416 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 5158783 (mod 8388608): B = 5942918098 (mod 9663676416), clock 30, endpoint 79417955 + 129140163 z. -/
def route65 : Chain :=
  ⟨⟨5942918098, 9663676416⟩, 30, [], 30⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5942918098 9663676416 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 5158808 (mod 8388608): B = 5942946898 (mod 9663676416), clock 30, endpoint 714765053 + 1162261467 z. -/
def route66 : Chain :=
  ⟨⟨5942946898, 9663676416⟩, 30, [], 30⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5942946898 9663676416 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 5158823 (mod 8388608): B = 5942964178 (mod 9663676416), clock 30, endpoint 714767132 + 1162261467 z. -/
def route67 : Chain :=
  ⟨⟨5942964178, 9663676416⟩, 30, [], 30⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5942964178 9663676416 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 5158914 (mod 8388608): B = 5943069010 (mod 9663676416), clock 30, endpoint 714779741 + 1162261467 z. -/
def route68 : Chain :=
  ⟨⟨5943069010, 9663676416⟩, 30, [], 30⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5943069010 9663676416 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 5159047 (mod 8388608): B = 5943222226 (mod 9663676416), clock 30, endpoint 2144394506 + 3486784401 z. -/
def route69 : Chain :=
  ⟨⟨5943222226, 9663676416⟩, 30, [], 30⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5943222226 9663676416 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 5159279 (mod 8388608): B = 5943489490 (mod 9663676416), clock 30, endpoint 714830312 + 1162261467 z. -/
def route70 : Chain :=
  ⟨⟨5943489490, 9663676416⟩, 30, [], 30⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5943489490 9663676416 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 5160371 (mod 8388608): B = 5944747474 (mod 9663676416), clock 30, endpoint 714981611 + 1162261467 z. -/
def route71 : Chain :=
  ⟨⟨5944747474, 9663676416⟩, 30, [], 30⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5944747474 9663676416 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 5160586 (mod 8388608): B = 5944995154 (mod 9663676416), clock 30, endpoint 715011401 + 1162261467 z. -/
def route72 : Chain :=
  ⟨⟨5944995154, 9663676416⟩, 30, [], 30⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5944995154 9663676416 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 5160814 (mod 8388608): B = 5945257810 (mod 9663676416), clock 30, endpoint 715042991 + 1162261467 z. -/
def route73 : Chain :=
  ⟨⟨5945257810, 9663676416⟩, 30, [], 30⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5945257810 9663676416 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 5161126 (mod 8388608): B = 5945617234 (mod 9663676416), clock 30, endpoint 715086218 + 1162261467 z. -/
def route74 : Chain :=
  ⟨⟨5945617234, 9663676416⟩, 30, [], 30⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5945617234 9663676416 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 5161154 (mod 8388608): B = 5945649490 (mod 9663676416), clock 30, endpoint 715090097 + 1162261467 z. -/
def route75 : Chain :=
  ⟨⟨5945649490, 9663676416⟩, 30, [], 30⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5945649490 9663676416 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 5161366 (mod 8388608): B = 5945893714 (mod 9663676416), clock 30, endpoint 715119470 + 1162261467 z. -/
def route76 : Chain :=
  ⟨⟨5945893714, 9663676416⟩, 30, [], 30⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5945893714 9663676416 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 5161398 (mod 8388608): B = 5945930578 (mod 9663676416), clock 30, endpoint 79458212 + 129140163 z. -/
def route77 : Chain :=
  ⟨⟨5945930578, 9663676416⟩, 30, [], 30⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5945930578 9663676416 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 5161967 (mod 8388608): B = 5946586066 (mod 9663676416), clock 30, endpoint 26488991 + 43046721 z. -/
def route78 : Chain :=
  ⟨⟨5946586066, 9663676416⟩, 30, [], 30⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5946586066 9663676416 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 5162194 (mod 8388608): B = 5946847570 (mod 9663676416), clock 30, endpoint 2145702575 + 3486784401 z. -/
def route79 : Chain :=
  ⟨⟨5946847570, 9663676416⟩, 30, [], 30⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5946847570 9663676416 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 5162422 (mod 8388608): B = 5947110226 (mod 9663676416), clock 30, endpoint 2145797345 + 3486784401 z. -/
def route80 : Chain :=
  ⟨⟨5947110226, 9663676416⟩, 30, [], 30⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5947110226 9663676416 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 5163096 (mod 8388608): B = 5947886674 (mod 9663676416), clock 30, endpoint 2146077497 + 3486784401 z. -/
def route81 : Chain :=
  ⟨⟨5947886674, 9663676416⟩, 30, [], 30⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5947886674 9663676416 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 5163944 (mod 8388608): B = 5948863570 (mod 9663676416), clock 30, endpoint 79497407 + 129140163 z. -/
def route82 : Chain :=
  ⟨⟨5948863570, 9663676416⟩, 30, [], 30⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5948863570 9663676416 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 5164069 (mod 8388608): B = 5949007570 (mod 9663676416), clock 30, endpoint 79499333 + 129140163 z. -/
def route83 : Chain :=
  ⟨⟨5949007570, 9663676416⟩, 30, [], 30⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5949007570 9663676416 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 5164286 (mod 8388608): B = 5949257554 (mod 9663676416), clock 30, endpoint 79502672 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨5949257554, 9663676416⟩, 30, [], 30⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5949257554 9663676416 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 5165426 (mod 8388608): B = 5950570834 (mod 9663676416), clock 30, endpoint 79520222 + 129140163 z. -/
def route85 : Chain :=
  ⟨⟨5950570834, 9663676416⟩, 30, [], 30⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5950570834 9663676416 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 5165438 (mod 8388608): B = 5950584658 (mod 9663676416), clock 30, endpoint 238561220 + 387420489 z. -/
def route86 : Chain :=
  ⟨⟨5950584658, 9663676416⟩, 30, [], 30⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5950584658 9663676416 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 5165618 (mod 8388608): B = 5950792018 (mod 9663676416), clock 30, endpoint 715708595 + 1162261467 z. -/
def route87 : Chain :=
  ⟨⟨5950792018, 9663676416⟩, 30, [], 30⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5950792018 9663676416 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 5166482 (mod 8388608): B = 5951787346 (mod 9663676416), clock 30, endpoint 715828304 + 1162261467 z. -/
def route88 : Chain :=
  ⟨⟨5951787346, 9663676416⟩, 30, [], 30⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5951787346 9663676416 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 5166659 (mod 8388608): B = 5951991250 (mod 9663676416), clock 30, endpoint 715852829 + 1162261467 z. -/
def route89 : Chain :=
  ⟨⟨5951991250, 9663676416⟩, 30, [], 30⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5951991250 9663676416 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 5167438 (mod 8388608): B = 5952888658 (mod 9663676416), clock 30, endpoint 238653587 + 387420489 z. -/
def route90 : Chain :=
  ⟨⟨5952888658, 9663676416⟩, 30, [], 30⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5952888658 9663676416 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 5168171 (mod 8388608): B = 5953733074 (mod 9663676416), clock 30, endpoint 716062319 + 1162261467 z. -/
def route91 : Chain :=
  ⟨⟨5953733074, 9663676416⟩, 30, [], 30⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5953733074 9663676416 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 5168514 (mod 8388608): B = 5954128210 (mod 9663676416), clock 30, endpoint 6444988580 + 10460353203 z. -/
def route92 : Chain :=
  ⟨⟨5954128210, 9663676416⟩, 30, [], 30⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5954128210 9663676416 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 5168815 (mod 8388608): B = 5954474962 (mod 9663676416), clock 30, endpoint 79572395 + 129140163 z. -/
def route93 : Chain :=
  ⟨⟨5954474962, 9663676416⟩, 30, [], 30⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5954474962 9663676416 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 5168856 (mod 8388608): B = 5954522194 (mod 9663676416), clock 30, endpoint 6445415045 + 10460353203 z. -/
def route94 : Chain :=
  ⟨⟨5954522194, 9663676416⟩, 30, [], 30⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5954522194 9663676416 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 5169043 (mod 8388608): B = 5954737618 (mod 9663676416), clock 30, endpoint 79575905 + 129140163 z. -/
def route95 : Chain :=
  ⟨⟨5954737618, 9663676416⟩, 30, [], 30⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5954737618 9663676416 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 5169795 (mod 8388608): B = 5955603922 (mod 9663676416), clock 30, endpoint 716287328 + 1162261467 z. -/
def route96 : Chain :=
  ⟨⟨5955603922, 9663676416⟩, 30, [], 30⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5955603922 9663676416 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 5170047 (mod 8388608): B = 5955894226 (mod 9663676416), clock 30, endpoint 26530454 + 43046721 z. -/
def route97 : Chain :=
  ⟨⟨5955894226, 9663676416⟩, 30, [], 30⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5955894226 9663676416 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 5170105 (mod 8388608): B = 5955961042 (mod 9663676416), clock 30, endpoint 238776761 + 387420489 z. -/
def route98 : Chain :=
  ⟨⟨5955961042, 9663676416⟩, 30, [], 30⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5955961042 9663676416 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 5170511 (mod 8388608): B = 5956428754 (mod 9663676416), clock 30, endpoint 79598504 + 129140163 z. -/
def route99 : Chain :=
  ⟨⟨5956428754, 9663676416⟩, 30, [], 30⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5956428754 9663676416 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 5171119 (mod 8388608): B = 5957129170 (mod 9663676416), clock 30, endpoint 79607864 + 129140163 z. -/
def route100 : Chain :=
  ⟨⟨5957129170, 9663676416⟩, 30, [], 30⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5957129170 9663676416 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 5171347 (mod 8388608): B = 5957391826 (mod 9663676416), clock 30, endpoint 79611374 + 129140163 z. -/
def route101 : Chain :=
  ⟨⟨5957391826, 9663676416⟩, 30, [], 30⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5957391826 9663676416 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 5171413 (mod 8388608): B = 5957467858 (mod 9663676416), clock 30, endpoint 238837169 + 387420489 z. -/
def route102 : Chain :=
  ⟨⟨5957467858, 9663676416⟩, 30, [], 30⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5957467858 9663676416 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 5171763 (mod 8388608): B = 5957871058 (mod 9663676416), clock 30, endpoint 2149679999 + 3486784401 z. -/
def route103 : Chain :=
  ⟨⟨5957871058, 9663676416⟩, 30, [], 30⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5957871058 9663676416 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 5171815 (mod 8388608): B = 5957930962 (mod 9663676416), clock 30, endpoint 238855736 + 387420489 z. -/
def route104 : Chain :=
  ⟨⟨5957930962, 9663676416⟩, 30, [], 30⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5957930962 9663676416 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 5171924 (mod 8388608): B = 5958056530 (mod 9663676416), clock 30, endpoint 716582306 + 1162261467 z. -/
def route105 : Chain :=
  ⟨⟨5958056530, 9663676416⟩, 30, [], 30⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5958056530 9663676416 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 5172112 (mod 8388608): B = 5958273106 (mod 9663676416), clock 30, endpoint 238869452 + 387420489 z. -/
def route106 : Chain :=
  ⟨⟨5958273106, 9663676416⟩, 30, [], 30⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5958273106 9663676416 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 5172499 (mod 8388608): B = 5958718930 (mod 9663676416), clock 30, endpoint 238887326 + 387420489 z. -/
def route107 : Chain :=
  ⟨⟨5958718930, 9663676416⟩, 30, [], 30⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5958718930 9663676416 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 5172584 (mod 8388608): B = 5958816850 (mod 9663676416), clock 30, endpoint 2150021252 + 3486784401 z. -/
def route108 : Chain :=
  ⟨⟨5958816850, 9663676416⟩, 30, [], 30⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5958816850 9663676416 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 5172880 (mod 8388608): B = 5959157842 (mod 9663676416), clock 30, endpoint 238904921 + 387420489 z. -/
def route109 : Chain :=
  ⟨⟨5959157842, 9663676416⟩, 30, [], 30⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5959157842 9663676416 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 5172993 (mod 8388608): B = 5959288018 (mod 9663676416), clock 30, endpoint 716730419 + 1162261467 z. -/
def route110 : Chain :=
  ⟨⟨5959288018, 9663676416⟩, 30, [], 30⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5959288018 9663676416 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 5173108 (mod 8388608): B = 5959420498 (mod 9663676416), clock 30, endpoint 238915451 + 387420489 z. -/
def route111 : Chain :=
  ⟨⟨5959420498, 9663676416⟩, 30, [], 30⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5959420498 9663676416 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 5173366 (mod 8388608): B = 5959717714 (mod 9663676416), clock 30, endpoint 238927367 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨5959717714, 9663676416⟩, 30, [], 30⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5959717714 9663676416 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 5173450 (mod 8388608): B = 5959814482 (mod 9663676416), clock 30, endpoint 238931246 + 387420489 z. -/
def route113 : Chain :=
  ⟨⟨5959814482, 9663676416⟩, 30, [], 30⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5959814482 9663676416 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 5173461 (mod 8388608): B = 5959827154 (mod 9663676416), clock 30, endpoint 716795264 + 1162261467 z. -/
def route114 : Chain :=
  ⟨⟨5959827154, 9663676416⟩, 30, [], 30⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5959827154 9663676416 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 5173492 (mod 8388608): B = 5959862866 (mod 9663676416), clock 30, endpoint 716799557 + 1162261467 z. -/
def route115 : Chain :=
  ⟨⟨5959862866, 9663676416⟩, 30, [], 30⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5959862866 9663676416 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 5173586 (mod 8388608): B = 5959971154 (mod 9663676416), clock 30, endpoint 716812580 + 1162261467 z. -/
def route116 : Chain :=
  ⟨⟨5959971154, 9663676416⟩, 30, [], 30⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5959971154 9663676416 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 5173842 (mod 8388608): B = 5960266066 (mod 9663676416), clock 30, endpoint 6451632443 + 10460353203 z. -/
def route117 : Chain :=
  ⟨⟨5960266066, 9663676416⟩, 30, [], 30⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5960266066 9663676416 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 5173867 (mod 8388608): B = 5960294866 (mod 9663676416), clock 30, endpoint 238950506 + 387420489 z. -/
def route118 : Chain :=
  ⟨⟨5960294866, 9663676416⟩, 30, [], 30⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5960294866 9663676416 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 5174195 (mod 8388608): B = 5960672722 (mod 9663676416), clock 30, endpoint 2150690879 + 3486784401 z. -/
def route119 : Chain :=
  ⟨⟨5960672722, 9663676416⟩, 30, [], 30⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5960672722 9663676416 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 5174278 (mod 8388608): B = 5960768338 (mod 9663676416), clock 30, endpoint 238969487 + 387420489 z. -/
def route120 : Chain :=
  ⟨⟨5960768338, 9663676416⟩, 30, [], 30⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5960768338 9663676416 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 5174392 (mod 8388608): B = 5960899666 (mod 9663676416), clock 30, endpoint 238974752 + 387420489 z. -/
def route121 : Chain :=
  ⟨⟨5960899666, 9663676416⟩, 30, [], 30⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5960899666 9663676416 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 5174498 (mod 8388608): B = 5961021778 (mod 9663676416), clock 30, endpoint 716938940 + 1162261467 z. -/
def route122 : Chain :=
  ⟨⟨5961021778, 9663676416⟩, 30, [], 30⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5961021778 9663676416 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 5174514 (mod 8388608): B = 5961040210 (mod 9663676416), clock 30, endpoint 238980386 + 387420489 z. -/
def route123 : Chain :=
  ⟨⟨5961040210, 9663676416⟩, 30, [], 30⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5961040210 9663676416 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 5174579 (mod 8388608): B = 5961115090 (mod 9663676416), clock 30, endpoint 716950163 + 1162261467 z. -/
def route124 : Chain :=
  ⟨⟨5961115090, 9663676416⟩, 30, [], 30⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5961115090 9663676416 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 5176135 (mod 8388608): B = 5962907602 (mod 9663676416), clock 30, endpoint 79685084 + 129140163 z. -/
def route125 : Chain :=
  ⟨⟨5962907602, 9663676416⟩, 30, [], 30⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5962907602 9663676416 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 5176646 (mod 8388608): B = 5963496274 (mod 9663676416), clock 30, endpoint 717236552 + 1162261467 z. -/
def route126 : Chain :=
  ⟨⟨5963496274, 9663676416⟩, 30, [], 30⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5963496274 9663676416 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 5176921 (mod 8388608): B = 5963813074 (mod 9663676416), clock 30, endpoint 239091551 + 387420489 z. -/
def route127 : Chain :=
  ⟨⟨5963813074, 9663676416⟩, 30, [], 30⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5963813074 9663676416 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 5177042 (mod 8388608): B = 5963952466 (mod 9663676416), clock 30, endpoint 2151874250 + 3486784401 z. -/
def route128 : Chain :=
  ⟨⟨5963952466, 9663676416⟩, 30, [], 30⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5963952466 9663676416 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 5177415 (mod 8388608): B = 5964382162 (mod 9663676416), clock 30, endpoint 239114369 + 387420489 z. -/
def route129 : Chain :=
  ⟨⟨5964382162, 9663676416⟩, 30, [], 30⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5964382162 9663676416 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 5177912 (mod 8388608): B = 5964954706 (mod 9663676416), clock 30, endpoint 2152235873 + 3486784401 z. -/
def route130 : Chain :=
  ⟨⟨5964954706, 9663676416⟩, 30, [], 30⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5964954706 9663676416 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 5178458 (mod 8388608): B = 5965583698 (mod 9663676416), clock 30, endpoint 717487607 + 1162261467 z. -/
def route131 : Chain :=
  ⟨⟨5965583698, 9663676416⟩, 30, [], 30⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5965583698 9663676416 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 5178750 (mod 8388608): B = 5965920082 (mod 9663676416), clock 30, endpoint 79725341 + 129140163 z. -/
def route132 : Chain :=
  ⟨⟨5965920082, 9663676416⟩, 30, [], 30⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5965920082 9663676416 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 5180643 (mod 8388608): B = 5968100818 (mod 9663676416), clock 30, endpoint 717790349 + 1162261467 z. -/
def route133 : Chain :=
  ⟨⟨5968100818, 9663676416⟩, 30, [], 30⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5968100818 9663676416 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 5180739 (mod 8388608): B = 5968211410 (mod 9663676416), clock 30, endpoint 239267882 + 387420489 z. -/
def route134 : Chain :=
  ⟨⟨5968211410, 9663676416⟩, 30, [], 30⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5968211410 9663676416 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 5180749 (mod 8388608): B = 5968222930 (mod 9663676416), clock 30, endpoint 26585372 + 43046721 z. -/
def route135 : Chain :=
  ⟨⟨5968222930, 9663676416⟩, 30, [], 30⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5968222930 9663676416 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 5180883 (mod 8388608): B = 5968377298 (mod 9663676416), clock 30, endpoint 239274533 + 387420489 z. -/
def route136 : Chain :=
  ⟨⟨5968377298, 9663676416⟩, 30, [], 30⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5968377298 9663676416 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 5180885 (mod 8388608): B = 5968379602 (mod 9663676416), clock 30, endpoint 79758209 + 129140163 z. -/
def route137 : Chain :=
  ⟨⟨5968379602, 9663676416⟩, 30, [], 30⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5968379602 9663676416 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 5181091 (mod 8388608): B = 5968616914 (mod 9663676416), clock 30, endpoint 26587127 + 43046721 z. -/
def route138 : Chain :=
  ⟨⟨5968616914, 9663676416⟩, 30, [], 30⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5968616914 9663676416 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 5181535 (mod 8388608): B = 5969128402 (mod 9663676416), clock 30, endpoint 2153741798 + 3486784401 z. -/
def route139 : Chain :=
  ⟨⟨5969128402, 9663676416⟩, 30, [], 30⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5969128402 9663676416 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 5181567 (mod 8388608): B = 5969165266 (mod 9663676416), clock 30, endpoint 239306123 + 387420489 z. -/
def route140 : Chain :=
  ⟨⟨5969165266, 9663676416⟩, 30, [], 30⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5969165266 9663676416 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 5181651 (mod 8388608): B = 5969262034 (mod 9663676416), clock 30, endpoint 239310002 + 387420489 z. -/
def route141 : Chain :=
  ⟨⟨5969262034, 9663676416⟩, 30, [], 30⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5969262034 9663676416 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 5181807 (mod 8388608): B = 5969441746 (mod 9663676416), clock 30, endpoint 717951620 + 1162261467 z. -/
def route142 : Chain :=
  ⟨⟨5969441746, 9663676416⟩, 30, [], 30⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5969441746 9663676416 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 5181906 (mod 8388608): B = 5969555794 (mod 9663676416), clock 30, endpoint 717965336 + 1162261467 z. -/
def route143 : Chain :=
  ⟨⟨5969555794, 9663676416⟩, 30, [], 30⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5969555794 9663676416 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 5182119 (mod 8388608): B = 5969801170 (mod 9663676416), clock 30, endpoint 6461953625 + 10460353203 z. -/
def route144 : Chain :=
  ⟨⟨5969801170, 9663676416⟩, 30, [], 30⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5969801170 9663676416 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 5182297 (mod 8388608): B = 5970006226 (mod 9663676416), clock 30, endpoint 239339837 + 387420489 z. -/
def route145 : Chain :=
  ⟨⟨5970006226, 9663676416⟩, 30, [], 30⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5970006226 9663676416 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 5182373 (mod 8388608): B = 5970093778 (mod 9663676416), clock 30, endpoint 239343347 + 387420489 z. -/
def route146 : Chain :=
  ⟨⟨5970093778, 9663676416⟩, 30, [], 30⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5970093778 9663676416 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 5182594 (mod 8388608): B = 5970348370 (mod 9663676416), clock 30, endpoint 2154181979 + 3486784401 z. -/
def route147 : Chain :=
  ⟨⟨5970348370, 9663676416⟩, 30, [], 30⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5970348370 9663676416 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 5182866 (mod 8388608): B = 5970661714 (mod 9663676416), clock 30, endpoint 2154295037 + 3486784401 z. -/
def route148 : Chain :=
  ⟨⟨5970661714, 9663676416⟩, 30, [], 30⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5970661714 9663676416 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 5182894 (mod 8388608): B = 5970693970 (mod 9663676416), clock 30, endpoint 718102226 + 1162261467 z. -/
def route149 : Chain :=
  ⟨⟨5970693970, 9663676416⟩, 30, [], 30⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5970693970 9663676416 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 5183232 (mod 8388608): B = 5971083346 (mod 9663676416), clock 30, endpoint 239383019 + 387420489 z. -/
def route150 : Chain :=
  ⟨⟨5971083346, 9663676416⟩, 30, [], 30⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5971083346 9663676416 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 5183251 (mod 8388608): B = 5971105234 (mod 9663676416), clock 30, endpoint 718151690 + 1162261467 z. -/
def route151 : Chain :=
  ⟨⟨5971105234, 9663676416⟩, 30, [], 30⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5971105234 9663676416 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 5183726 (mod 8388608): B = 5971652434 (mod 9663676416), clock 30, endpoint 239405834 + 387420489 z. -/
def route152 : Chain :=
  ⟨⟨5971652434, 9663676416⟩, 30, [], 30⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5971652434 9663676416 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 5184030 (mod 8388608): B = 5972002642 (mod 9663676416), clock 30, endpoint 239419874 + 387420489 z. -/
def route153 : Chain :=
  ⟨⟨5972002642, 9663676416⟩, 30, [], 30⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5972002642 9663676416 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 5184562 (mod 8388608): B = 5972615506 (mod 9663676416), clock 30, endpoint 239444444 + 387420489 z. -/
def route154 : Chain :=
  ⟨⟨5972615506, 9663676416⟩, 30, [], 30⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5972615506 9663676416 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 5184847 (mod 8388608): B = 5972943826 (mod 9663676416), clock 30, endpoint 718372820 + 1162261467 z. -/
def route155 : Chain :=
  ⟨⟨5972943826, 9663676416⟩, 30, [], 30⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5972943826 9663676416 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 5184975 (mod 8388608): B = 5973091282 (mod 9663676416), clock 30, endpoint 79821173 + 129140163 z. -/
def route156 : Chain :=
  ⟨⟨5973091282, 9663676416⟩, 30, [], 30⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5973091282 9663676416 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 5185075 (mod 8388608): B = 5973206482 (mod 9663676416), clock 30, endpoint 718404410 + 1162261467 z. -/
def route157 : Chain :=
  ⟨⟨5973206482, 9663676416⟩, 30, [], 30⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5973206482 9663676416 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 5186266 (mod 8388608): B = 5974578514 (mod 9663676416), clock 30, endpoint 2155708271 + 3486784401 z. -/
def route158 : Chain :=
  ⟨⟨5974578514, 9663676416⟩, 30, [], 30⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5974578514 9663676416 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 5186289 (mod 8388608): B = 5974605010 (mod 9663676416), clock 30, endpoint 718572611 + 1162261467 z. -/
def route159 : Chain :=
  ⟨⟨5974605010, 9663676416⟩, 30, [], 30⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5974605010 9663676416 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 5187312 (mod 8388608): B = 5975783506 (mod 9663676416), clock 30, endpoint 239571452 + 387420489 z. -/
def route160 : Chain :=
  ⟨⟨5975783506, 9663676416⟩, 30, [], 30⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5975783506 9663676416 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 5187711 (mod 8388608): B = 5976243154 (mod 9663676416), clock 30, endpoint 79863293 + 129140163 z. -/
def route161 : Chain :=
  ⟨⟨5976243154, 9663676416⟩, 30, [], 30⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5976243154 9663676416 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 5188416 (mod 8388608): B = 5977055314 (mod 9663676416), clock 30, endpoint 2156601935 + 3486784401 z. -/
def route162 : Chain :=
  ⟨⟨5977055314, 9663676416⟩, 30, [], 30⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5977055314 9663676416 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 5188484 (mod 8388608): B = 5977133650 (mod 9663676416), clock 30, endpoint 239625578 + 387420489 z. -/
def route163 : Chain :=
  ⟨⟨5977133650, 9663676416⟩, 30, [], 30⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5977133650 9663676416 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 5189092 (mod 8388608): B = 5977834066 (mod 9663676416), clock 30, endpoint 239653658 + 387420489 z. -/
def route164 : Chain :=
  ⟨⟨5977834066, 9663676416⟩, 30, [], 30⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5977834066 9663676416 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 5189108 (mod 8388608): B = 5977852498 (mod 9663676416), clock 30, endpoint 718963190 + 1162261467 z. -/
def route165 : Chain :=
  ⟨⟨5977852498, 9663676416⟩, 30, [], 30⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5977852498 9663676416 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 5189527 (mod 8388608): B = 5978335186 (mod 9663676416), clock 30, endpoint 26630417 + 43046721 z. -/
def route166 : Chain :=
  ⟨⟨5978335186, 9663676416⟩, 30, [], 30⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5978335186 9663676416 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 5189674 (mod 8388608): B = 5978504530 (mod 9663676416), clock 30, endpoint 6471374492 + 10460353203 z. -/
def route167 : Chain :=
  ⟨⟨5978504530, 9663676416⟩, 30, [], 30⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5978504530 9663676416 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 5189727 (mod 8388608): B = 5978565586 (mod 9663676416), clock 30, endpoint 719048954 + 1162261467 z. -/
def route168 : Chain :=
  ⟨⟨5978565586, 9663676416⟩, 30, [], 30⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5978565586 9663676416 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 5190640 (mod 8388608): B = 5979617362 (mod 9663676416), clock 30, endpoint 239725151 + 387420489 z. -/
def route169 : Chain :=
  ⟨⟨5979617362, 9663676416⟩, 30, [], 30⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5979617362 9663676416 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 5191262 (mod 8388608): B = 5980333906 (mod 9663676416), clock 30, endpoint 719261633 + 1162261467 z. -/
def route170 : Chain :=
  ⟨⟨5980333906, 9663676416⟩, 30, [], 30⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5980333906 9663676416 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 5192111 (mod 8388608): B = 5981311954 (mod 9663676416), clock 30, endpoint 719379263 + 1162261467 z. -/
def route171 : Chain :=
  ⟨⟨5981311954, 9663676416⟩, 30, [], 30⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5981311954 9663676416 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 5192448 (mod 8388608): B = 5981700178 (mod 9663676416), clock 30, endpoint 719425955 + 1162261467 z. -/
def route172 : Chain :=
  ⟨⟨5981700178, 9663676416⟩, 30, [], 30⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5981700178 9663676416 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 5192874 (mod 8388608): B = 5982190930 (mod 9663676416), clock 30, endpoint 2158454933 + 3486784401 z. -/
def route173 : Chain :=
  ⟨⟨5982190930, 9663676416⟩, 30, [], 30⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5982190930 9663676416 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 5193383 (mod 8388608): B = 5982777298 (mod 9663676416), clock 30, endpoint 6475999511 + 10460353203 z. -/
def route174 : Chain :=
  ⟨⟨5982777298, 9663676416⟩, 30, [], 30⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5982777298 9663676416 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 5193934 (mod 8388608): B = 5983412050 (mod 9663676416), clock 30, endpoint 2158895531 + 3486784401 z. -/
def route175 : Chain :=
  ⟨⟨5983412050, 9663676416⟩, 30, [], 30⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5983412050 9663676416 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 5194131 (mod 8388608): B = 5983638994 (mod 9663676416), clock 30, endpoint 2158977422 + 3486784401 z. -/
def route176 : Chain :=
  ⟨⟨5983638994, 9663676416⟩, 30, [], 30⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5983638994 9663676416 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 5194266 (mod 8388608): B = 5983794514 (mod 9663676416), clock 30, endpoint 2159033528 + 3486784401 z. -/
def route177 : Chain :=
  ⟨⟨5983794514, 9663676416⟩, 30, [], 30⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5983794514 9663676416 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 5195499 (mod 8388608): B = 5985214930 (mod 9663676416), clock 30, endpoint 239949560 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨5985214930, 9663676416⟩, 30, [], 30⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5985214930 9663676416 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 5195868 (mod 8388608): B = 5985640018 (mod 9663676416), clock 30, endpoint 719899805 + 1162261467 z. -/
def route179 : Chain :=
  ⟨⟨5985640018, 9663676416⟩, 30, [], 30⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5985640018 9663676416 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 5196305 (mod 8388608): B = 5986143442 (mod 9663676416), clock 30, endpoint 239986784 + 387420489 z. -/
def route180 : Chain :=
  ⟨⟨5986143442, 9663676416⟩, 30, [], 30⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5986143442 9663676416 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 5196419 (mod 8388608): B = 5986274770 (mod 9663676416), clock 30, endpoint 239992049 + 387420489 z. -/
def route181 : Chain :=
  ⟨⟨5986274770, 9663676416⟩, 30, [], 30⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5986274770 9663676416 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 5196511 (mod 8388608): B = 5986380754 (mod 9663676416), clock 30, endpoint 719988893 + 1162261467 z. -/
def route182 : Chain :=
  ⟨⟨5986380754, 9663676416⟩, 30, [], 30⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5986380754 9663676416 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 5197038 (mod 8388608): B = 5986987858 (mod 9663676416), clock 30, endpoint 720061913 + 1162261467 z. -/
def route183 : Chain :=
  ⟨⟨5986987858, 9663676416⟩, 30, [], 30⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5986987858 9663676416 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 5197847 (mod 8388608): B = 5987919826 (mod 9663676416), clock 30, endpoint 720173999 + 1162261467 z. -/
def route184 : Chain :=
  ⟨⟨5987919826, 9663676416⟩, 30, [], 30⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5987919826 9663676416 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 5198354 (mod 8388608): B = 5988503890 (mod 9663676416), clock 30, endpoint 2160732734 + 3486784401 z. -/
def route185 : Chain :=
  ⟨⟨5988503890, 9663676416⟩, 30, [], 30⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5988503890 9663676416 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 5198427 (mod 8388608): B = 5988587986 (mod 9663676416), clock 30, endpoint 80028263 + 129140163 z. -/
def route186 : Chain :=
  ⟨⟨5988587986, 9663676416⟩, 30, [], 30⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5988587986 9663676416 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 5198437 (mod 8388608): B = 5988599506 (mod 9663676416), clock 30, endpoint 720255746 + 1162261467 z. -/
def route187 : Chain :=
  ⟨⟨5988599506, 9663676416⟩, 30, [], 30⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5988599506 9663676416 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 5198533 (mod 8388608): B = 5988710098 (mod 9663676416), clock 30, endpoint 26676632 + 43046721 z. -/
def route188 : Chain :=
  ⟨⟨5988710098, 9663676416⟩, 30, [], 30⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5988710098 9663676416 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 5199064 (mod 8388608): B = 5989321810 (mod 9663676416), clock 30, endpoint 240114206 + 387420489 z. -/
def route189 : Chain :=
  ⟨⟨5989321810, 9663676416⟩, 30, [], 30⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5989321810 9663676416 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 5199178 (mod 8388608): B = 5989453138 (mod 9663676416), clock 30, endpoint 240119471 + 387420489 z. -/
def route190 : Chain :=
  ⟨⟨5989453138, 9663676416⟩, 30, [], 30⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5989453138 9663676416 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 5199203 (mod 8388608): B = 5989481938 (mod 9663676416), clock 30, endpoint 26680070 + 43046721 z. -/
def route191 : Chain :=
  ⟨⟨5989481938, 9663676416⟩, 30, [], 30⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5989481938 9663676416 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 5199919 (mod 8388608): B = 5990306770 (mod 9663676416), clock 30, endpoint 720461081 + 1162261467 z. -/
def route192 : Chain :=
  ⟨⟨5990306770, 9663676416⟩, 30, [], 30⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5990306770 9663676416 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 5200185 (mod 8388608): B = 5990613202 (mod 9663676416), clock 30, endpoint 720497936 + 1162261467 z. -/
def route193 : Chain :=
  ⟨⟨5990613202, 9663676416⟩, 30, [], 30⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5990613202 9663676416 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 5200959 (mod 8388608): B = 5991504850 (mod 9663676416), clock 30, endpoint 80067242 + 129140163 z. -/
def route194 : Chain :=
  ⟨⟨5991504850, 9663676416⟩, 30, [], 30⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5991504850 9663676416 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 5201093 (mod 8388608): B = 5991659218 (mod 9663676416), clock 30, endpoint 240207914 + 387420489 z. -/
def route195 : Chain :=
  ⟨⟨5991659218, 9663676416⟩, 30, [], 30⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5991659218 9663676416 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 5201465 (mod 8388608): B = 5992087762 (mod 9663676416), clock 30, endpoint 240225095 + 387420489 z. -/
def route196 : Chain :=
  ⟨⟨5992087762, 9663676416⟩, 30, [], 30⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5992087762 9663676416 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 5201643 (mod 8388608): B = 5992292818 (mod 9663676416), clock 30, endpoint 80077772 + 129140163 z. -/
def route197 : Chain :=
  ⟨⟨5992292818, 9663676416⟩, 30, [], 30⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5992292818 9663676416 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 5201833 (mod 8388608): B = 5992511698 (mod 9663676416), clock 30, endpoint 80080697 + 129140163 z. -/
def route198 : Chain :=
  ⟨⟨5992511698, 9663676416⟩, 30, [], 30⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5992511698 9663676416 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 5201969 (mod 8388608): B = 5992668370 (mod 9663676416), clock 30, endpoint 720745112 + 1162261467 z. -/
def route199 : Chain :=
  ⟨⟨5992668370, 9663676416⟩, 30, [], 30⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5992668370 9663676416 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 5202275 (mod 8388608): B = 5993020882 (mod 9663676416), clock 30, endpoint 720787511 + 1162261467 z. -/
def route200 : Chain :=
  ⟨⟨5993020882, 9663676416⟩, 30, [], 30⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5993020882 9663676416 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 5202759 (mod 8388608): B = 5993578450 (mod 9663676416), clock 30, endpoint 80094953 + 129140163 z. -/
def route201 : Chain :=
  ⟨⟨5993578450, 9663676416⟩, 30, [], 30⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5993578450 9663676416 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 5202802 (mod 8388608): B = 5993627986 (mod 9663676416), clock 30, endpoint 240286844 + 387420489 z. -/
def route202 : Chain :=
  ⟨⟨5993627986, 9663676416⟩, 30, [], 30⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5993627986 9663676416 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 5203128 (mod 8388608): B = 5994003538 (mod 9663676416), clock 30, endpoint 2162717081 + 3486784401 z. -/
def route203 : Chain :=
  ⟨⟨5994003538, 9663676416⟩, 30, [], 30⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5994003538 9663676416 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 5203246 (mod 8388608): B = 5994139474 (mod 9663676416), clock 30, endpoint 720922043 + 1162261467 z. -/
def route204 : Chain :=
  ⟨⟨5994139474, 9663676416⟩, 30, [], 30⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5994139474 9663676416 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 5203610 (mod 8388608): B = 5994558802 (mod 9663676416), clock 30, endpoint 720972476 + 1162261467 z. -/
def route205 : Chain :=
  ⟨⟨5994558802, 9663676416⟩, 30, [], 30⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5994558802 9663676416 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 5203648 (mod 8388608): B = 5994602578 (mod 9663676416), clock 30, endpoint 720977741 + 1162261467 z. -/
def route206 : Chain :=
  ⟨⟨5994602578, 9663676416⟩, 30, [], 30⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5994602578 9663676416 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 5204163 (mod 8388608): B = 5995195858 (mod 9663676416), clock 30, endpoint 240349700 + 387420489 z. -/
def route207 : Chain :=
  ⟨⟨5995195858, 9663676416⟩, 30, [], 30⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5995195858 9663676416 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 5204453 (mod 8388608): B = 5995529938 (mod 9663676416), clock 30, endpoint 2163267830 + 3486784401 z. -/
def route208 : Chain :=
  ⟨⟨5995529938, 9663676416⟩, 30, [], 30⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5995529938 9663676416 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 5204569 (mod 8388608): B = 5995663570 (mod 9663676416), clock 30, endpoint 80122817 + 129140163 z. -/
def route209 : Chain :=
  ⟨⟨5995663570, 9663676416⟩, 30, [], 30⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5995663570 9663676416 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 5204802 (mod 8388608): B = 5995931986 (mod 9663676416), clock 30, endpoint 240379211 + 387420489 z. -/
def route210 : Chain :=
  ⟨⟨5995931986, 9663676416⟩, 30, [], 30⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5995931986 9663676416 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 5204814 (mod 8388608): B = 5995945810 (mod 9663676416), clock 30, endpoint 721139294 + 1162261467 z. -/
def route211 : Chain :=
  ⟨⟨5995945810, 9663676416⟩, 30, [], 30⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5995945810 9663676416 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 5204911 (mod 8388608): B = 5996057554 (mod 9663676416), clock 30, endpoint 80128082 + 129140163 z. -/
def route212 : Chain :=
  ⟨⟨5996057554, 9663676416⟩, 30, [], 30⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5996057554 9663676416 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 5205076 (mod 8388608): B = 5996247634 (mod 9663676416), clock 30, endpoint 240391865 + 387420489 z. -/
def route213 : Chain :=
  ⟨⟨5996247634, 9663676416⟩, 30, [], 30⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5996247634 9663676416 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 5205403 (mod 8388608): B = 5996624338 (mod 9663676416), clock 30, endpoint 2163662705 + 3486784401 z. -/
def route214 : Chain :=
  ⟨⟨5996624338, 9663676416⟩, 30, [], 30⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5996624338 9663676416 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 5205592 (mod 8388608): B = 5996842066 (mod 9663676416), clock 30, endpoint 721247087 + 1162261467 z. -/
def route215 : Chain :=
  ⟨⟨5996842066, 9663676416⟩, 30, [], 30⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5996842066 9663676416 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 5205752 (mod 8388608): B = 5997026386 (mod 9663676416), clock 30, endpoint 240423086 + 387420489 z. -/
def route216 : Chain :=
  ⟨⟨5997026386, 9663676416⟩, 30, [], 30⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5997026386 9663676416 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 5205861 (mod 8388608): B = 5997151954 (mod 9663676416), clock 30, endpoint 80142707 + 129140163 z. -/
def route217 : Chain :=
  ⟨⟨5997151954, 9663676416⟩, 30, [], 30⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5997151954 9663676416 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 5206068 (mod 8388608): B = 5997390418 (mod 9663676416), clock 30, endpoint 721313039 + 1162261467 z. -/
def route218 : Chain :=
  ⟨⟨5997390418, 9663676416⟩, 30, [], 30⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5997390418 9663676416 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 5206580 (mod 8388608): B = 5997980242 (mod 9663676416), clock 30, endpoint 721383977 + 1162261467 z. -/
def route219 : Chain :=
  ⟨⟨5997980242, 9663676416⟩, 30, [], 30⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5997980242 9663676416 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 5206889 (mod 8388608): B = 5998336210 (mod 9663676416), clock 30, endpoint 721426790 + 1162261467 z. -/
def route220 : Chain :=
  ⟨⟨5998336210, 9663676416⟩, 30, [], 30⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5998336210 9663676416 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 5207079 (mod 8388608): B = 5998555090 (mod 9663676416), clock 30, endpoint 721453115 + 1162261467 z. -/
def route221 : Chain :=
  ⟨⟨5998555090, 9663676416⟩, 30, [], 30⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5998555090 9663676416 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 5207269 (mod 8388608): B = 5998773970 (mod 9663676416), clock 30, endpoint 721479440 + 1162261467 z. -/
def route222 : Chain :=
  ⟨⟨5998773970, 9663676416⟩, 30, [], 30⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5998773970 9663676416 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 5207774 (mod 8388608): B = 5999355730 (mod 9663676416), clock 30, endpoint 240516470 + 387420489 z. -/
def route223 : Chain :=
  ⟨⟨5999355730, 9663676416⟩, 30, [], 30⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5999355730 9663676416 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 5207987 (mod 8388608): B = 5999601106 (mod 9663676416), clock 30, endpoint 240526307 + 387420489 z. -/
def route224 : Chain :=
  ⟨⟨5999601106, 9663676416⟩, 30, [], 30⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5999601106 9663676416 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 5208894 (mod 8388608): B = 6000645970 (mod 9663676416), clock 30, endpoint 80189399 + 129140163 z. -/
def route225 : Chain :=
  ⟨⟨6000645970, 9663676416⟩, 30, [], 30⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6000645970 9663676416 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 5208938 (mod 8388608): B = 6000696658 (mod 9663676416), clock 30, endpoint 721710683 + 1162261467 z. -/
def route226 : Chain :=
  ⟨⟨6000696658, 9663676416⟩, 30, [], 30⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6000696658 9663676416 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 5208958 (mod 8388608): B = 6000719698 (mod 9663676416), clock 30, endpoint 240571154 + 387420489 z. -/
def route227 : Chain :=
  ⟨⟨6000719698, 9663676416⟩, 30, [], 30⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6000719698 9663676416 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 5209040 (mod 8388608): B = 6000814162 (mod 9663676416), clock 30, endpoint 721724816 + 1162261467 z. -/
def route228 : Chain :=
  ⟨⟨6000814162, 9663676416⟩, 30, [], 30⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6000814162 9663676416 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 5209127 (mod 8388608): B = 6000914386 (mod 9663676416), clock 30, endpoint 240578957 + 387420489 z. -/
def route229 : Chain :=
  ⟨⟨6000914386, 9663676416⟩, 30, [], 30⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6000914386 9663676416 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 5209134 (mod 8388608): B = 6000922450 (mod 9663676416), clock 30, endpoint 6495640553 + 10460353203 z. -/
def route230 : Chain :=
  ⟨⟨6000922450, 9663676416⟩, 30, [], 30⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6000922450 9663676416 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 5209136 (mod 8388608): B = 6000924754 (mod 9663676416), clock 30, endpoint 80193125 + 129140163 z. -/
def route231 : Chain :=
  ⟨⟨6000924754, 9663676416⟩, 30, [], 30⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6000924754 9663676416 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 5209144 (mod 8388608): B = 6000933970 (mod 9663676416), clock 30, endpoint 721739225 + 1162261467 z. -/
def route232 : Chain :=
  ⟨⟨6000933970, 9663676416⟩, 30, [], 30⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6000933970 9663676416 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 5209150 (mod 8388608): B = 6000940882 (mod 9663676416), clock 30, endpoint 80193341 + 129140163 z. -/
def route233 : Chain :=
  ⟨⟨6000940882, 9663676416⟩, 30, [], 30⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6000940882 9663676416 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 5209336 (mod 8388608): B = 6001155154 (mod 9663676416), clock 30, endpoint 721765829 + 1162261467 z. -/
def route234 : Chain :=
  ⟨⟨6001155154, 9663676416⟩, 30, [], 30⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6001155154 9663676416 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 5209394 (mod 8388608): B = 6001221970 (mod 9663676416), clock 30, endpoint 721773863 + 1162261467 z. -/
def route235 : Chain :=
  ⟨⟨6001221970, 9663676416⟩, 30, [], 30⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6001221970 9663676416 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 5210355 (mod 8388608): B = 6002329042 (mod 9663676416), clock 30, endpoint 6497163110 + 10460353203 z. -/
def route236 : Chain :=
  ⟨⟨6002329042, 9663676416⟩, 30, [], 30⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6002329042 9663676416 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 5210478 (mod 8388608): B = 6002470738 (mod 9663676416), clock 30, endpoint 2165772161 + 3486784401 z. -/
def route237 : Chain :=
  ⟨⟨6002470738, 9663676416⟩, 30, [], 30⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6002470738 9663676416 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 5211633 (mod 8388608): B = 6003801298 (mod 9663676416), clock 30, endpoint 2166252245 + 3486784401 z. -/
def route238 : Chain :=
  ⟨⟨6003801298, 9663676416⟩, 30, [], 30⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6003801298 9663676416 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 5211749 (mod 8388608): B = 6003934930 (mod 9663676416), clock 30, endpoint 240700052 + 387420489 z. -/
def route239 : Chain :=
  ⟨⟨6003934930, 9663676416⟩, 30, [], 30⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6003934930 9663676416 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 5211955 (mod 8388608): B = 6004172242 (mod 9663676416), clock 30, endpoint 2166386087 + 3486784401 z. -/
def route240 : Chain :=
  ⟨⟨6004172242, 9663676416⟩, 30, [], 30⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6004172242 9663676416 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 5212008 (mod 8388608): B = 6004233298 (mod 9663676416), clock 30, endpoint 2166408119 + 3486784401 z. -/
def route241 : Chain :=
  ⟨⟨6004233298, 9663676416⟩, 30, [], 30⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6004233298 9663676416 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 5212511 (mod 8388608): B = 6004812754 (mod 9663676416), clock 30, endpoint 722205731 + 1162261467 z. -/
def route242 : Chain :=
  ⟨⟨6004812754, 9663676416⟩, 30, [], 30⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6004812754 9663676416 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 5212787 (mod 8388608): B = 6005130706 (mod 9663676416), clock 30, endpoint 722243972 + 1162261467 z. -/
def route243 : Chain :=
  ⟨⟨6005130706, 9663676416⟩, 30, [], 30⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6005130706 9663676416 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 5212920 (mod 8388608): B = 6005283922 (mod 9663676416), clock 30, endpoint 2166787199 + 3486784401 z. -/
def route244 : Chain :=
  ⟨⟨6005283922, 9663676416⟩, 30, [], 30⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6005283922 9663676416 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 5213231 (mod 8388608): B = 6005642194 (mod 9663676416), clock 30, endpoint 240768497 + 387420489 z. -/
def route245 : Chain :=
  ⟨⟨6005642194, 9663676416⟩, 30, [], 30⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6005642194 9663676416 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 5213315 (mod 8388608): B = 6005738962 (mod 9663676416), clock 30, endpoint 240772376 + 387420489 z. -/
def route246 : Chain :=
  ⟨⟨6005738962, 9663676416⟩, 30, [], 30⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6005738962 9663676416 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 5213543 (mod 8388608): B = 6006001618 (mod 9663676416), clock 30, endpoint 240782906 + 387420489 z. -/
def route247 : Chain :=
  ⟨⟨6006001618, 9663676416⟩, 30, [], 30⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6006001618 9663676416 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 5213570 (mod 8388608): B = 6006032722 (mod 9663676416), clock 30, endpoint 722352458 + 1162261467 z. -/
def route248 : Chain :=
  ⟨⟨6006032722, 9663676416⟩, 30, [], 30⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6006032722 9663676416 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 5213646 (mod 8388608): B = 6006120274 (mod 9663676416), clock 30, endpoint 722362988 + 1162261467 z. -/
def route249 : Chain :=
  ⟨⟨6006120274, 9663676416⟩, 30, [], 30⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6006120274 9663676416 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 5213961 (mod 8388608): B = 6006483154 (mod 9663676416), clock 30, endpoint 240802211 + 387420489 z. -/
def route250 : Chain :=
  ⟨⟨6006483154, 9663676416⟩, 30, [], 30⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6006483154 9663676416 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 5213989 (mod 8388608): B = 6006515410 (mod 9663676416), clock 30, endpoint 240803504 + 387420489 z. -/
def route251 : Chain :=
  ⟨⟨6006515410, 9663676416⟩, 30, [], 30⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6006515410 9663676416 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 5214151 (mod 8388608): B = 6006702034 (mod 9663676416), clock 30, endpoint 240810986 + 387420489 z. -/
def route252 : Chain :=
  ⟨⟨6006702034, 9663676416⟩, 30, [], 30⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6006702034 9663676416 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 5214181 (mod 8388608): B = 6006736594 (mod 9663676416), clock 30, endpoint 240812372 + 387420489 z. -/
def route253 : Chain :=
  ⟨⟨6006736594, 9663676416⟩, 30, [], 30⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6006736594 9663676416 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 5214487 (mod 8388608): B = 6007089106 (mod 9663676416), clock 30, endpoint 80275502 + 129140163 z. -/
def route254 : Chain :=
  ⟨⟨6007089106, 9663676416⟩, 30, [], 30⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6007089106 9663676416 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 5214520 (mod 8388608): B = 6007127122 (mod 9663676416), clock 30, endpoint 722484083 + 1162261467 z. -/
def route255 : Chain :=
  ⟨⟨6007127122, 9663676416⟩, 30, [], 30⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6007127122 9663676416 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 5214974 (mod 8388608): B = 6007650130 (mod 9663676416), clock 30, endpoint 80282999 + 129140163 z. -/
def route256 : Chain :=
  ⟨⟨6007650130, 9663676416⟩, 30, [], 30⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6007650130 9663676416 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 5216302 (mod 8388608): B = 6009179986 (mod 9663676416), clock 30, endpoint 240910328 + 387420489 z. -/
def route257 : Chain :=
  ⟨⟨6009179986, 9663676416⟩, 30, [], 30⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6009179986 9663676416 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 5216511 (mod 8388608): B = 6009420754 (mod 9663676416), clock 30, endpoint 722759942 + 1162261467 z. -/
def route258 : Chain :=
  ⟨⟨6009420754, 9663676416⟩, 30, [], 30⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6009420754 9663676416 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 5216517 (mod 8388608): B = 6009427666 (mod 9663676416), clock 30, endpoint 26768918 + 43046721 z. -/
def route259 : Chain :=
  ⟨⟨6009427666, 9663676416⟩, 30, [], 30⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6009427666 9663676416 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 5217223 (mod 8388608): B = 6010240978 (mod 9663676416), clock 30, endpoint 80317622 + 129140163 z. -/
def route260 : Chain :=
  ⟨⟨6010240978, 9663676416⟩, 30, [], 30⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6010240978 9663676416 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 5217259 (mod 8388608): B = 6010282450 (mod 9663676416), clock 30, endpoint 240954527 + 387420489 z. -/
def route261 : Chain :=
  ⟨⟨6010282450, 9663676416⟩, 30, [], 30⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6010282450 9663676416 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 5217839 (mod 8388608): B = 6010950610 (mod 9663676416), clock 30, endpoint 722943938 + 1162261467 z. -/
def route262 : Chain :=
  ⟨⟨6010950610, 9663676416⟩, 30, [], 30⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6010950610 9663676416 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 5218159 (mod 8388608): B = 6011319250 (mod 9663676416), clock 30, endpoint 80332031 + 129140163 z. -/
def route263 : Chain :=
  ⟨⟨6011319250, 9663676416⟩, 30, [], 30⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6011319250 9663676416 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 5218442 (mod 8388608): B = 6011645266 (mod 9663676416), clock 30, endpoint 6507247367 + 10460353203 z. -/
def route264 : Chain :=
  ⟨⟨6011645266, 9663676416⟩, 30, [], 30⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6011645266 9663676416 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 5218501 (mod 8388608): B = 6011713234 (mod 9663676416), clock 30, endpoint 80337296 + 129140163 z. -/
def route265 : Chain :=
  ⟨⟨6011713234, 9663676416⟩, 30, [], 30⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6011713234 9663676416 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 5218737 (mod 8388608): B = 6011985106 (mod 9663676416), clock 30, endpoint 2169205073 + 3486784401 z. -/
def route266 : Chain :=
  ⟨⟨6011985106, 9663676416⟩, 30, [], 30⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6011985106 9663676416 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 5218791 (mod 8388608): B = 6012047314 (mod 9663676416), clock 30, endpoint 723075842 + 1162261467 z. -/
def route267 : Chain :=
  ⟨⟨6012047314, 9663676416⟩, 30, [], 30⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6012047314 9663676416 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 5219249 (mod 8388608): B = 6012574930 (mod 9663676416), clock 30, endpoint 2169417890 + 3486784401 z. -/
def route268 : Chain :=
  ⟨⟨6012574930, 9663676416⟩, 30, [], 30⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6012574930 9663676416 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 5219527 (mod 8388608): B = 6012895186 (mod 9663676416), clock 30, endpoint 80353091 + 129140163 z. -/
def route269 : Chain :=
  ⟨⟨6012895186, 9663676416⟩, 30, [], 30⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6012895186 9663676416 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 5219586 (mod 8388608): B = 6012963154 (mod 9663676416), clock 30, endpoint 2169557966 + 3486784401 z. -/
def route270 : Chain :=
  ⟨⟨6012963154, 9663676416⟩, 30, [], 30⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6012963154 9663676416 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 5219603 (mod 8388608): B = 6012982738 (mod 9663676416), clock 30, endpoint 80354261 + 129140163 z. -/
def route271 : Chain :=
  ⟨⟨6012982738, 9663676416⟩, 30, [], 30⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6012982738 9663676416 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 5219646 (mod 8388608): B = 6013032274 (mod 9663676416), clock 30, endpoint 241064768 + 387420489 z. -/
def route272 : Chain :=
  ⟨⟨6013032274, 9663676416⟩, 30, [], 30⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6013032274 9663676416 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 5220142 (mod 8388608): B = 6013603666 (mod 9663676416), clock 30, endpoint 723263024 + 1162261467 z. -/
def route273 : Chain :=
  ⟨⟨6013603666, 9663676416⟩, 30, [], 30⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6013603666 9663676416 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 5220300 (mod 8388608): B = 6013785682 (mod 9663676416), clock 30, endpoint 241094972 + 387420489 z. -/
def route274 : Chain :=
  ⟨⟨6013785682, 9663676416⟩, 30, [], 30⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6013785682 9663676416 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 5220308 (mod 8388608): B = 6013794898 (mod 9663676416), clock 30, endpoint 2169858071 + 3486784401 z. -/
def route275 : Chain :=
  ⟨⟨6013794898, 9663676416⟩, 30, [], 30⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6013794898 9663676416 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 5220325 (mod 8388608): B = 6013814482 (mod 9663676416), clock 30, endpoint 80365376 + 129140163 z. -/
def route276 : Chain :=
  ⟨⟨6013814482, 9663676416⟩, 30, [], 30⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6013814482 9663676416 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 5220946 (mod 8388608): B = 6014529874 (mod 9663676416), clock 30, endpoint 241124807 + 387420489 z. -/
def route277 : Chain :=
  ⟨⟨6014529874, 9663676416⟩, 30, [], 30⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6014529874 9663676416 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 5221191 (mod 8388608): B = 6014812114 (mod 9663676416), clock 30, endpoint 26792903 + 43046721 z. -/
def route278 : Chain :=
  ⟨⟨6014812114, 9663676416⟩, 30, [], 30⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6014812114 9663676416 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 5221299 (mod 8388608): B = 6014936530 (mod 9663676416), clock 30, endpoint 723423332 + 1162261467 z. -/
def route279 : Chain :=
  ⟨⟨6014936530, 9663676416⟩, 30, [], 30⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6014936530 9663676416 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 5221326 (mod 8388608): B = 6014967634 (mod 9663676416), clock 30, endpoint 241142357 + 387420489 z. -/
def route280 : Chain :=
  ⟨⟨6014967634, 9663676416⟩, 30, [], 30⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6014967634 9663676416 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 5221440 (mod 8388608): B = 6015098962 (mod 9663676416), clock 30, endpoint 241147622 + 387420489 z. -/
def route281 : Chain :=
  ⟨⟨6015098962, 9663676416⟩, 30, [], 30⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6015098962 9663676416 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 5221645 (mod 8388608): B = 6015335122 (mod 9663676416), clock 30, endpoint 241157090 + 387420489 z. -/
def route282 : Chain :=
  ⟨⟨6015335122, 9663676416⟩, 30, [], 30⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6015335122 9663676416 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 5221647 (mod 8388608): B = 6015337426 (mod 9663676416), clock 30, endpoint 26795243 + 43046721 z. -/
def route283 : Chain :=
  ⟨⟨6015337426, 9663676416⟩, 30, [], 30⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6015337426 9663676416 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 5221890 (mod 8388608): B = 6015617362 (mod 9663676416), clock 30, endpoint 80389469 + 129140163 z. -/
def route284 : Chain :=
  ⟨⟨6015617362, 9663676416⟩, 30, [], 30⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6015617362 9663676416 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 5221896 (mod 8388608): B = 6015624274 (mod 9663676416), clock 30, endpoint 241168682 + 387420489 z. -/
def route285 : Chain :=
  ⟨⟨6015624274, 9663676416⟩, 30, [], 30⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6015624274 9663676416 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 5222200 (mod 8388608): B = 6015974482 (mod 9663676416), clock 30, endpoint 241182722 + 387420489 z. -/
def route286 : Chain :=
  ⟨⟨6015974482, 9663676416⟩, 30, [], 30⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6015974482 9663676416 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 5222407 (mod 8388608): B = 6016212946 (mod 9663676416), clock 30, endpoint 723576845 + 1162261467 z. -/
def route287 : Chain :=
  ⟨⟨6016212946, 9663676416⟩, 30, [], 30⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6016212946 9663676416 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 5222759 (mod 8388608): B = 6016618450 (mod 9663676416), clock 30, endpoint 723625616 + 1162261467 z. -/
def route288 : Chain :=
  ⟨⟨6016618450, 9663676416⟩, 30, [], 30⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6016618450 9663676416 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 5222842 (mod 8388608): B = 6016714066 (mod 9663676416), clock 30, endpoint 6512734034 + 10460353203 z. -/
def route289 : Chain :=
  ⟨⟨6016714066, 9663676416⟩, 30, [], 30⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6016714066 9663676416 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 5222960 (mod 8388608): B = 6016850002 (mod 9663676416), clock 30, endpoint 241217822 + 387420489 z. -/
def route290 : Chain :=
  ⟨⟨6016850002, 9663676416⟩, 30, [], 30⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6016850002 9663676416 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 5223154 (mod 8388608): B = 6017073490 (mod 9663676416), clock 30, endpoint 723680345 + 1162261467 z. -/
def route291 : Chain :=
  ⟨⟨6017073490, 9663676416⟩, 30, [], 30⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6017073490 9663676416 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 5223510 (mod 8388608): B = 6017483602 (mod 9663676416), clock 30, endpoint 80414408 + 129140163 z. -/
def route292 : Chain :=
  ⟨⟨6017483602, 9663676416⟩, 30, [], 30⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6017483602 9663676416 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 5223775 (mod 8388608): B = 6017788882 (mod 9663676416), clock 30, endpoint 723766385 + 1162261467 z. -/
def route293 : Chain :=
  ⟨⟨6017788882, 9663676416⟩, 30, [], 30⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6017788882 9663676416 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 5224308 (mod 8388608): B = 6018402898 (mod 9663676416), clock 30, endpoint 80426693 + 129140163 z. -/
def route294 : Chain :=
  ⟨⟨6018402898, 9663676416⟩, 30, [], 30⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6018402898 9663676416 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 5224324 (mod 8388608): B = 6018421330 (mod 9663676416), clock 30, endpoint 723842450 + 1162261467 z. -/
def route295 : Chain :=
  ⟨⟨6018421330, 9663676416⟩, 30, [], 30⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6018421330 9663676416 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 5224769 (mod 8388608): B = 6018933970 (mod 9663676416), clock 30, endpoint 2171712323 + 3486784401 z. -/
def route296 : Chain :=
  ⟨⟨6018933970, 9663676416⟩, 30, [], 30⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6018933970 9663676416 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 5225955 (mod 8388608): B = 6020300242 (mod 9663676416), clock 30, endpoint 8939117 + 14348907 z. -/
def route297 : Chain :=
  ⟨⟨6020300242, 9663676416⟩, 30, [], 30⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6020300242 9663676416 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 5226543 (mod 8388608): B = 6020977618 (mod 9663676416), clock 30, endpoint 2172449693 + 3486784401 z. -/
def route298 : Chain :=
  ⟨⟨6020977618, 9663676416⟩, 30, [], 30⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6020977618 9663676416 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 5226763 (mod 8388608): B = 6021231058 (mod 9663676416), clock 30, endpoint 26821496 + 43046721 z. -/
def route299 : Chain :=
  ⟨⟨6021231058, 9663676416⟩, 30, [], 30⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6021231058 9663676416 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 5226878 (mod 8388608): B = 6021363538 (mod 9663676416), clock 30, endpoint 724196315 + 1162261467 z. -/
def route300 : Chain :=
  ⟨⟨6021363538, 9663676416⟩, 30, [], 30⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6021363538 9663676416 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 5227840 (mod 8388608): B = 6022471762 (mod 9663676416), clock 30, endpoint 2172988802 + 3486784401 z. -/
def route301 : Chain :=
  ⟨⟨6022471762, 9663676416⟩, 30, [], 30⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6022471762 9663676416 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 5228542 (mod 8388608): B = 6023280466 (mod 9663676416), clock 30, endpoint 2173280591 + 3486784401 z. -/
def route302 : Chain :=
  ⟨⟨6023280466, 9663676416⟩, 30, [], 30⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6023280466 9663676416 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 5228737 (mod 8388608): B = 6023505106 (mod 9663676416), clock 30, endpoint 2173361645 + 3486784401 z. -/
def route303 : Chain :=
  ⟨⟨6023505106, 9663676416⟩, 30, [], 30⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6023505106 9663676416 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 5228951 (mod 8388608): B = 6023751634 (mod 9663676416), clock 30, endpoint 724483532 + 1162261467 z. -/
def route304 : Chain :=
  ⟨⟨6023751634, 9663676416⟩, 30, [], 30⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6023751634 9663676416 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 5228982 (mod 8388608): B = 6023787346 (mod 9663676416), clock 30, endpoint 80498648 + 129140163 z. -/
def route305 : Chain :=
  ⟨⟨6023787346, 9663676416⟩, 30, [], 30⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6023787346 9663676416 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 5229033 (mod 8388608): B = 6023846098 (mod 9663676416), clock 30, endpoint 241498298 + 387420489 z. -/
def route306 : Chain :=
  ⟨⟨6023846098, 9663676416⟩, 30, [], 30⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6023846098 9663676416 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 5229613 (mod 8388608): B = 6024514258 (mod 9663676416), clock 30, endpoint 26836121 + 43046721 z. -/
def route307 : Chain :=
  ⟨⟨6024514258, 9663676416⟩, 30, [], 30⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6024514258 9663676416 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 5229831 (mod 8388608): B = 6024765394 (mod 9663676416), clock 30, endpoint 241535153 + 387420489 z. -/
def route308 : Chain :=
  ⟨⟨6024765394, 9663676416⟩, 30, [], 30⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6024765394 9663676416 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 5229907 (mod 8388608): B = 6024852946 (mod 9663676416), clock 30, endpoint 241538663 + 387420489 z. -/
def route309 : Chain :=
  ⟨⟨6024852946, 9663676416⟩, 30, [], 30⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6024852946 9663676416 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 5229934 (mod 8388608): B = 6024884050 (mod 9663676416), clock 30, endpoint 724619729 + 1162261467 z. -/
def route310 : Chain :=
  ⟨⟨6024884050, 9663676416⟩, 30, [], 30⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6024884050 9663676416 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 5230104 (mod 8388608): B = 6025079890 (mod 9663676416), clock 30, endpoint 6521789540 + 10460353203 z. -/
def route311 : Chain :=
  ⟨⟨6025079890, 9663676416⟩, 30, [], 30⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6025079890 9663676416 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 5230200 (mod 8388608): B = 6025190482 (mod 9663676416), clock 30, endpoint 724656584 + 1162261467 z. -/
def route312 : Chain :=
  ⟨⟨6025190482, 9663676416⟩, 30, [], 30⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6025190482 9663676416 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 5230622 (mod 8388608): B = 6025676626 (mod 9663676416), clock 30, endpoint 2174145158 + 3486784401 z. -/
def route313 : Chain :=
  ⟨⟨6025676626, 9663676416⟩, 30, [], 30⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6025676626 9663676416 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 5230690 (mod 8388608): B = 6025754962 (mod 9663676416), clock 30, endpoint 241574825 + 387420489 z. -/
def route314 : Chain :=
  ⟨⟨6025754962, 9663676416⟩, 30, [], 30⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6025754962 9663676416 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 5230743 (mod 8388608): B = 6025816018 (mod 9663676416), clock 30, endpoint 241577273 + 387420489 z. -/
def route315 : Chain :=
  ⟨⟨6025816018, 9663676416⟩, 30, [], 30⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6025816018 9663676416 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 5231013 (mod 8388608): B = 6026127058 (mod 9663676416), clock 30, endpoint 724769228 + 1162261467 z. -/
def route316 : Chain :=
  ⟨⟨6026127058, 9663676416⟩, 30, [], 30⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6026127058 9663676416 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 5231237 (mod 8388608): B = 6026385106 (mod 9663676416), clock 30, endpoint 241600088 + 387420489 z. -/
def route317 : Chain :=
  ⟨⟨6026385106, 9663676416⟩, 30, [], 30⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6026385106 9663676416 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 5231449 (mod 8388608): B = 6026629330 (mod 9663676416), clock 30, endpoint 724829636 + 1162261467 z. -/
def route318 : Chain :=
  ⟨⟨6026629330, 9663676416⟩, 30, [], 30⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6026629330 9663676416 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 5232427 (mod 8388608): B = 6027755986 (mod 9663676416), clock 30, endpoint 724965140 + 1162261467 z. -/
def route319 : Chain :=
  ⟨⟨6027755986, 9663676416⟩, 30, [], 30⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6027755986 9663676416 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 5232719 (mod 8388608): B = 6028092370 (mod 9663676416), clock 30, endpoint 241668533 + 387420489 z. -/
def route320 : Chain :=
  ⟨⟨6028092370, 9663676416⟩, 30, [], 30⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6028092370 9663676416 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 5232727 (mod 8388608): B = 6028101586 (mod 9663676416), clock 30, endpoint 80556302 + 129140163 z. -/
def route321 : Chain :=
  ⟨⟨6028101586, 9663676416⟩, 30, [], 30⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6028101586 9663676416 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 5232883 (mod 8388608): B = 6028281298 (mod 9663676416), clock 30, endpoint 725028320 + 1162261467 z. -/
def route322 : Chain :=
  ⟨⟨6028281298, 9663676416⟩, 30, [], 30⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6028281298 9663676416 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 5233061 (mod 8388608): B = 6028486354 (mod 9663676416), clock 30, endpoint 241684328 + 387420489 z. -/
def route323 : Chain :=
  ⟨⟨6028486354, 9663676416⟩, 30, [], 30⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6028486354 9663676416 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 5233063 (mod 8388608): B = 6028488658 (mod 9663676416), clock 30, endpoint 725053259 + 1162261467 z. -/
def route324 : Chain :=
  ⟨⟨6028488658, 9663676416⟩, 30, [], 30⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6028488658 9663676416 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 5233205 (mod 8388608): B = 6028652242 (mod 9663676416), clock 30, endpoint 241690979 + 387420489 z. -/
def route325 : Chain :=
  ⟨⟨6028652242, 9663676416⟩, 30, [], 30⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6028652242 9663676416 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 5233649 (mod 8388608): B = 6029163730 (mod 9663676416), clock 30, endpoint 80570495 + 129140163 z. -/
def route326 : Chain :=
  ⟨⟨6029163730, 9663676416⟩, 30, [], 30⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6029163730 9663676416 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 5234333 (mod 8388608): B = 6029951698 (mod 9663676416), clock 30, endpoint 80581025 + 129140163 z. -/
def route327 : Chain :=
  ⟨⟨6029951698, 9663676416⟩, 30, [], 30⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6029951698 9663676416 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 5234437 (mod 8388608): B = 6030071506 (mod 9663676416), clock 30, endpoint 80582627 + 129140163 z. -/
def route328 : Chain :=
  ⟨⟨6030071506, 9663676416⟩, 30, [], 30⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6030071506 9663676416 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 5235107 (mod 8388608): B = 6030843346 (mod 9663676416), clock 30, endpoint 80592941 + 129140163 z. -/
def route329 : Chain :=
  ⟨⟨6030843346, 9663676416⟩, 30, [], 30⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6030843346 9663676416 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 5235480 (mod 8388608): B = 6031273042 (mod 9663676416), clock 30, endpoint 725388140 + 1162261467 z. -/
def route330 : Chain :=
  ⟨⟨6031273042, 9663676416⟩, 30, [], 30⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6031273042 9663676416 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 5235952 (mod 8388608): B = 6031816786 (mod 9663676416), clock 30, endpoint 8956217 + 14348907 z. -/
def route331 : Chain :=
  ⟨⟨6031816786, 9663676416⟩, 30, [], 30⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6031816786 9663676416 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 5236466 (mod 8388608): B = 6032408914 (mod 9663676416), clock 30, endpoint 241841585 + 387420489 z. -/
def route332 : Chain :=
  ⟨⟨6032408914, 9663676416⟩, 30, [], 30⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6032408914 9663676416 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 5236778 (mod 8388608): B = 6032768338 (mod 9663676416), clock 30, endpoint 241855994 + 387420489 z. -/
def route333 : Chain :=
  ⟨⟨6032768338, 9663676416⟩, 30, [], 30⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6032768338 9663676416 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 5237142 (mod 8388608): B = 6033187666 (mod 9663676416), clock 30, endpoint 725618414 + 1162261467 z. -/
def route334 : Chain :=
  ⟨⟨6033187666, 9663676416⟩, 30, [], 30⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6033187666 9663676416 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 5237165 (mod 8388608): B = 6033214162 (mod 9663676416), clock 30, endpoint 26874875 + 43046721 z. -/
def route335 : Chain :=
  ⟨⟨6033214162, 9663676416⟩, 30, [], 30⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6033214162 9663676416 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 5237234 (mod 8388608): B = 6033293650 (mod 9663676416), clock 30, endpoint 241877054 + 387420489 z. -/
def route336 : Chain :=
  ⟨⟨6033293650, 9663676416⟩, 30, [], 30⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6033293650 9663676416 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 5237347 (mod 8388608): B = 6033423826 (mod 9663676416), clock 30, endpoint 725646818 + 1162261467 z. -/
def route337 : Chain :=
  ⟨⟨6033423826, 9663676416⟩, 30, [], 30⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6033423826 9663676416 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 5237386 (mod 8388608): B = 6033468754 (mod 9663676416), clock 30, endpoint 241884074 + 387420489 z. -/
def route338 : Chain :=
  ⟨⟨6033468754, 9663676416⟩, 30, [], 30⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6033468754 9663676416 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 5237460 (mod 8388608): B = 6033554002 (mod 9663676416), clock 30, endpoint 2176987421 + 3486784401 z. -/
def route339 : Chain :=
  ⟨⟨6033554002, 9663676416⟩, 30, [], 30⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6033554002 9663676416 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 5238302 (mod 8388608): B = 6034523986 (mod 9663676416), clock 30, endpoint 725779136 + 1162261467 z. -/
def route340 : Chain :=
  ⟨⟨6034523986, 9663676416⟩, 30, [], 30⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6034523986 9663676416 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 5238367 (mod 8388608): B = 6034598866 (mod 9663676416), clock 30, endpoint 2177364422 + 3486784401 z. -/
def route341 : Chain :=
  ⟨⟨6034598866, 9663676416⟩, 30, [], 30⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6034598866 9663676416 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 5238526 (mod 8388608): B = 6034782034 (mod 9663676416), clock 30, endpoint 241936724 + 387420489 z. -/
def route342 : Chain :=
  ⟨⟨6034782034, 9663676416⟩, 30, [], 30⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6034782034 9663676416 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 5238551 (mod 8388608): B = 6034810834 (mod 9663676416), clock 30, endpoint 80645960 + 129140163 z. -/
def route343 : Chain :=
  ⟨⟨6034810834, 9663676416⟩, 30, [], 30⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6034810834 9663676416 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 5238743 (mod 8388608): B = 6035032018 (mod 9663676416), clock 30, endpoint 725840237 + 1162261467 z. -/
def route344 : Chain :=
  ⟨⟨6035032018, 9663676416⟩, 30, [], 30⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6035032018 9663676416 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 5238895 (mod 8388608): B = 6035207122 (mod 9663676416), clock 30, endpoint 725861297 + 1162261467 z. -/
def route345 : Chain :=
  ⟨⟨6035207122, 9663676416⟩, 30, [], 30⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6035207122 9663676416 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 5238978 (mod 8388608): B = 6035302738 (mod 9663676416), clock 30, endpoint 725872796 + 1162261467 z. -/
def route346 : Chain :=
  ⟨⟨6035302738, 9663676416⟩, 30, [], 30⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6035302738 9663676416 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 5239655 (mod 8388608): B = 6036082642 (mod 9663676416), clock 30, endpoint 725966597 + 1162261467 z. -/
def route347 : Chain :=
  ⟨⟨6036082642, 9663676416⟩, 30, [], 30⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6036082642 9663676416 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 5239955 (mod 8388608): B = 6036428242 (mod 9663676416), clock 30, endpoint 242002721 + 387420489 z. -/
def route348 : Chain :=
  ⟨⟨6036428242, 9663676416⟩, 30, [], 30⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6036428242 9663676416 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 5240482 (mod 8388608): B = 6037035346 (mod 9663676416), clock 30, endpoint 80675687 + 129140163 z. -/
def route349 : Chain :=
  ⟨⟨6037035346, 9663676416⟩, 30, [], 30⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6037035346 9663676416 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 5240487 (mod 8388608): B = 6037041106 (mod 9663676416), clock 30, endpoint 242027291 + 387420489 z. -/
def route350 : Chain :=
  ⟨⟨6037041106, 9663676416⟩, 30, [], 30⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6037041106 9663676416 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 5240791 (mod 8388608): B = 6037391314 (mod 9663676416), clock 30, endpoint 242041331 + 387420489 z. -/
def route351 : Chain :=
  ⟨⟨6037391314, 9663676416⟩, 30, [], 30⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6037391314 9663676416 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 5241074 (mod 8388608): B = 6037717330 (mod 9663676416), clock 30, endpoint 726163202 + 1162261467 z. -/
def route352 : Chain :=
  ⟨⟨6037717330, 9663676416⟩, 30, [], 30⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6037717330 9663676416 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 5241474 (mod 8388608): B = 6038178130 (mod 9663676416), clock 30, endpoint 2178655868 + 3486784401 z. -/
def route353 : Chain :=
  ⟨⟨6038178130, 9663676416⟩, 30, [], 30⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6038178130 9663676416 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 5241582 (mod 8388608): B = 6038302546 (mod 9663676416), clock 30, endpoint 2178700760 + 3486784401 z. -/
def route354 : Chain :=
  ⟨⟨6038302546, 9663676416⟩, 30, [], 30⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6038302546 9663676416 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 5242159 (mod 8388608): B = 6038967250 (mod 9663676416), clock 30, endpoint 242104511 + 387420489 z. -/
def route355 : Chain :=
  ⟨⟨6038967250, 9663676416⟩, 30, [], 30⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6038967250 9663676416 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 5242367 (mod 8388608): B = 6039206866 (mod 9663676416), clock 30, endpoint 26901569 + 43046721 z. -/
def route356 : Chain :=
  ⟨⟨6039206866, 9663676416⟩, 30, [], 30⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6039206866 9663676416 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 5242828 (mod 8388608): B = 6039737938 (mod 9663676416), clock 30, endpoint 242135408 + 387420489 z. -/
def route357 : Chain :=
  ⟨⟨6039737938, 9663676416⟩, 30, [], 30⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6039737938 9663676416 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 5242951 (mod 8388608): B = 6039879634 (mod 9663676416), clock 30, endpoint 26904566 + 43046721 z. -/
def route358 : Chain :=
  ⟨⟨6039879634, 9663676416⟩, 30, [], 30⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6039879634 9663676416 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 5243294 (mod 8388608): B = 6040274770 (mod 9663676416), clock 30, endpoint 80718977 + 129140163 z. -/
def route359 : Chain :=
  ⟨⟨6040274770, 9663676416⟩, 30, [], 30⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6040274770 9663676416 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 5243444 (mod 8388608): B = 6040447570 (mod 9663676416), clock 30, endpoint 2179474715 + 3486784401 z. -/
def route360 : Chain :=
  ⟨⟨6040447570, 9663676416⟩, 30, [], 30⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6040447570 9663676416 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 5243505 (mod 8388608): B = 6040517842 (mod 9663676416), clock 30, endpoint 2179500068 + 3486784401 z. -/
def route361 : Chain :=
  ⟨⟨6040517842, 9663676416⟩, 30, [], 30⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6040517842 9663676416 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 5243562 (mod 8388608): B = 6040583506 (mod 9663676416), clock 30, endpoint 726507920 + 1162261467 z. -/
def route362 : Chain :=
  ⟨⟨6040583506, 9663676416⟩, 30, [], 30⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6040583506 9663676416 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 5243672 (mod 8388608): B = 6040710226 (mod 9663676416), clock 30, endpoint 2179569482 + 3486784401 z. -/
def route363 : Chain :=
  ⟨⟨6040710226, 9663676416⟩, 30, [], 30⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6040710226 9663676416 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 5244273 (mod 8388608): B = 6041402578 (mod 9663676416), clock 30, endpoint 726606431 + 1162261467 z. -/
def route364 : Chain :=
  ⟨⟨6041402578, 9663676416⟩, 30, [], 30⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6041402578 9663676416 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 5244325 (mod 8388608): B = 6041462482 (mod 9663676416), clock 30, endpoint 242204546 + 387420489 z. -/
def route365 : Chain :=
  ⟨⟨6041462482, 9663676416⟩, 30, [], 30⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6041462482 9663676416 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 5244679 (mod 8388608): B = 6041870290 (mod 9663676416), clock 30, endpoint 726662684 + 1162261467 z. -/
def route366 : Chain :=
  ⟨⟨6041870290, 9663676416⟩, 30, [], 30⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6041870290 9663676416 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 5244784 (mod 8388608): B = 6041991250 (mod 9663676416), clock 30, endpoint 80741915 + 129140163 z. -/
def route367 : Chain :=
  ⟨⟨6041991250, 9663676416⟩, 30, [], 30⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6041991250 9663676416 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 5244907 (mod 8388608): B = 6042132946 (mod 9663676416), clock 30, endpoint 726694274 + 1162261467 z. -/
def route368 : Chain :=
  ⟨⟨6042132946, 9663676416⟩, 30, [], 30⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6042132946 9663676416 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 5245033 (mod 8388608): B = 6042278098 (mod 9663676416), clock 30, endpoint 726711731 + 1162261467 z. -/
def route369 : Chain :=
  ⟨⟨6042278098, 9663676416⟩, 30, [], 30⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6042278098 9663676416 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 5245207 (mod 8388608): B = 6042478546 (mod 9663676416), clock 30, endpoint 242245280 + 387420489 z. -/
def route370 : Chain :=
  ⟨⟨6042478546, 9663676416⟩, 30, [], 30⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6042478546 9663676416 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 5245397 (mod 8388608): B = 6042697426 (mod 9663676416), clock 30, endpoint 242254055 + 387420489 z. -/
def route371 : Chain :=
  ⟨⟨6042697426, 9663676416⟩, 30, [], 30⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6042697426 9663676416 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 5245576 (mod 8388608): B = 6042903634 (mod 9663676416), clock 30, endpoint 726786965 + 1162261467 z. -/
def route372 : Chain :=
  ⟨⟨6042903634, 9663676416⟩, 30, [], 30⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6042903634 9663676416 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 5245891 (mod 8388608): B = 6043266514 (mod 9663676416), clock 30, endpoint 242276870 + 387420489 z. -/
def route373 : Chain :=
  ⟨⟨6043266514, 9663676416⟩, 30, [], 30⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6043266514 9663676416 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 5246184 (mod 8388608): B = 6043604050 (mod 9663676416), clock 30, endpoint 726871205 + 1162261467 z. -/
def route374 : Chain :=
  ⟨⟨6043604050, 9663676416⟩, 30, [], 30⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6043604050 9663676416 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 5246265 (mod 8388608): B = 6043697362 (mod 9663676416), clock 30, endpoint 80764715 + 129140163 z. -/
def route375 : Chain :=
  ⟨⟨6043697362, 9663676416⟩, 30, [], 30⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6043697362 9663676416 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 5246309 (mod 8388608): B = 6043748050 (mod 9663676416), clock 30, endpoint 242296175 + 387420489 z. -/
def route376 : Chain :=
  ⟨⟨6043748050, 9663676416⟩, 30, [], 30⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6043748050 9663676416 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 5246503 (mod 8388608): B = 6043971538 (mod 9663676416), clock 30, endpoint 726915404 + 1162261467 z. -/
def route377 : Chain :=
  ⟨⟨6043971538, 9663676416⟩, 30, [], 30⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6043971538 9663676416 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 5246741 (mod 8388608): B = 6044245714 (mod 9663676416), clock 30, endpoint 26924015 + 43046721 z. -/
def route378 : Chain :=
  ⟨⟨6044245714, 9663676416⟩, 30, [], 30⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6044245714 9663676416 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 5247459 (mod 8388608): B = 6045072850 (mod 9663676416), clock 30, endpoint 8975900 + 14348907 z. -/
def route379 : Chain :=
  ⟨⟨6045072850, 9663676416⟩, 30, [], 30⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6045072850 9663676416 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 5247639 (mod 8388608): B = 6045280210 (mod 9663676416), clock 30, endpoint 242357600 + 387420489 z. -/
def route380 : Chain :=
  ⟨⟨6045280210, 9663676416⟩, 30, [], 30⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6045280210 9663676416 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 5248006 (mod 8388608): B = 6045702994 (mod 9663676416), clock 30, endpoint 80791517 + 129140163 z. -/
def route381 : Chain :=
  ⟨⟨6045702994, 9663676416⟩, 30, [], 30⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6045702994 9663676416 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 5248037 (mod 8388608): B = 6045738706 (mod 9663676416), clock 30, endpoint 80791994 + 129140163 z. -/
def route382 : Chain :=
  ⟨⟨6045738706, 9663676416⟩, 30, [], 30⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6045738706 9663676416 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 5248247 (mod 8388608): B = 6045980626 (mod 9663676416), clock 30, endpoint 242385680 + 387420489 z. -/
def route383 : Chain :=
  ⟨⟨6045980626, 9663676416⟩, 30, [], 30⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6045980626 9663676416 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 5248745 (mod 8388608): B = 6046554322 (mod 9663676416), clock 30, endpoint 727226039 + 1162261467 z. -/
def route384 : Chain :=
  ⟨⟨6046554322, 9663676416⟩, 30, [], 30⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6046554322 9663676416 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 5249087 (mod 8388608): B = 6046948306 (mod 9663676416), clock 30, endpoint 727273424 + 1162261467 z. -/
def route385 : Chain :=
  ⟨⟨6046948306, 9663676416⟩, 30, [], 30⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6046948306 9663676416 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 5249183 (mod 8388608): B = 6047058898 (mod 9663676416), clock 30, endpoint 727286723 + 1162261467 z. -/
def route386 : Chain :=
  ⟨⟨6047058898, 9663676416⟩, 30, [], 30⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6047058898 9663676416 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 5249778 (mod 8388608): B = 6047744338 (mod 9663676416), clock 30, endpoint 2182107485 + 3486784401 z. -/
def route387 : Chain :=
  ⟨⟨6047744338, 9663676416⟩, 30, [], 30⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6047744338 9663676416 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 5250277 (mod 8388608): B = 6048319186 (mod 9663676416), clock 30, endpoint 19640834093 + 31381059609 z. -/
def route388 : Chain :=
  ⟨⟨6048319186, 9663676416⟩, 30, [], 30⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6048319186 9663676416 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 5250455 (mod 8388608): B = 6048524242 (mod 9663676416), clock 30, endpoint 727462964 + 1162261467 z. -/
def route389 : Chain :=
  ⟨⟨6048524242, 9663676416⟩, 30, [], 30⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6048524242 9663676416 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 5250459 (mod 8388608): B = 6048528850 (mod 9663676416), clock 30, endpoint 242487839 + 387420489 z. -/
def route390 : Chain :=
  ⟨⟨6048528850, 9663676416⟩, 30, [], 30⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6048528850 9663676416 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 5250507 (mod 8388608): B = 6048584146 (mod 9663676416), clock 30, endpoint 80830019 + 129140163 z. -/
def route391 : Chain :=
  ⟨⟨6048584146, 9663676416⟩, 30, [], 30⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6048584146 9663676416 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 5251151 (mod 8388608): B = 6049326034 (mod 9663676416), clock 30, endpoint 2182678184 + 3486784401 z. -/
def route392 : Chain :=
  ⟨⟨6049326034, 9663676416⟩, 30, [], 30⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6049326034 9663676416 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 5251305 (mod 8388608): B = 6049503442 (mod 9663676416), clock 30, endpoint 80842304 + 129140163 z. -/
def route393 : Chain :=
  ⟨⟨6049503442, 9663676416⟩, 30, [], 30⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6049503442 9663676416 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 5251310 (mod 8388608): B = 6049509202 (mod 9663676416), clock 30, endpoint 242527142 + 387420489 z. -/
def route394 : Chain :=
  ⟨⟨6049509202, 9663676416⟩, 30, [], 30⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6049509202 9663676416 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 5251533 (mod 8388608): B = 6049766098 (mod 9663676416), clock 30, endpoint 80845814 + 129140163 z. -/
def route395 : Chain :=
  ⟨⟨6049766098, 9663676416⟩, 30, [], 30⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6049766098 9663676416 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 5252082 (mod 8388608): B = 6050398546 (mod 9663676416), clock 30, endpoint 727688387 + 1162261467 z. -/
def route396 : Chain :=
  ⟨⟨6050398546, 9663676416⟩, 30, [], 30⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6050398546 9663676416 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 5252298 (mod 8388608): B = 6050647378 (mod 9663676416), clock 30, endpoint 242572772 + 387420489 z. -/
def route397 : Chain :=
  ⟨⟨6050647378, 9663676416⟩, 30, [], 30⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6050647378 9663676416 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 5252526 (mod 8388608): B = 6050910034 (mod 9663676416), clock 30, endpoint 242583302 + 387420489 z. -/
def route398 : Chain :=
  ⟨⟨6050910034, 9663676416⟩, 30, [], 30⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6050910034 9663676416 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 5252610 (mod 8388608): B = 6051006802 (mod 9663676416), clock 30, endpoint 242587181 + 387420489 z. -/
def route399 : Chain :=
  ⟨⟨6051006802, 9663676416⟩, 30, [], 30⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6051006802 9663676416 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 5252848 (mod 8388608): B = 6051280978 (mod 9663676416), clock 30, endpoint 26955353 + 43046721 z. -/
def route400 : Chain :=
  ⟨⟨6051280978, 9663676416⟩, 30, [], 30⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6051280978 9663676416 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 5252950 (mod 8388608): B = 6051398482 (mod 9663676416), clock 30, endpoint 2183425949 + 3486784401 z. -/
def route401 : Chain :=
  ⟨⟨6051398482, 9663676416⟩, 30, [], 30⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6051398482 9663676416 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 5253015 (mod 8388608): B = 6051473362 (mod 9663676416), clock 30, endpoint 80868629 + 129140163 z. -/
def route402 : Chain :=
  ⟨⟨6051473362, 9663676416⟩, 30, [], 30⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6051473362 9663676416 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 5253066 (mod 8388608): B = 6051532114 (mod 9663676416), clock 30, endpoint 242608241 + 387420489 z. -/
def route403 : Chain :=
  ⟨⟨6051532114, 9663676416⟩, 30, [], 30⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6051532114 9663676416 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 5253369 (mod 8388608): B = 6051881170 (mod 9663676416), clock 30, endpoint 242622236 + 387420489 z. -/
def route404 : Chain :=
  ⟨⟨6051881170, 9663676416⟩, 30, [], 30⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6051881170 9663676416 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 5253430 (mod 8388608): B = 6051951442 (mod 9663676416), clock 30, endpoint 727875155 + 1162261467 z. -/
def route405 : Chain :=
  ⟨⟨6051951442, 9663676416⟩, 30, [], 30⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6051951442 9663676416 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 5253653 (mod 8388608): B = 6052208338 (mod 9663676416), clock 30, endpoint 26959484 + 43046721 z. -/
def route406 : Chain :=
  ⟨⟨6052208338, 9663676416⟩, 30, [], 30⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6052208338 9663676416 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 5253711 (mod 8388608): B = 6052275154 (mod 9663676416), clock 30, endpoint 242638031 + 387420489 z. -/
def route407 : Chain :=
  ⟨⟨6052275154, 9663676416⟩, 30, [], 30⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6052275154 9663676416 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 5254195 (mod 8388608): B = 6052832722 (mod 9663676416), clock 30, endpoint 727981148 + 1162261467 z. -/
def route408 : Chain :=
  ⟨⟨6052832722, 9663676416⟩, 30, [], 30⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6052832722 9663676416 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 5254541 (mod 8388608): B = 6053231314 (mod 9663676416), clock 30, endpoint 8988014 + 14348907 z. -/
def route409 : Chain :=
  ⟨⟨6053231314, 9663676416⟩, 30, [], 30⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6053231314 9663676416 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 5254810 (mod 8388608): B = 6053541202 (mod 9663676416), clock 30, endpoint 728066357 + 1162261467 z. -/
def route410 : Chain :=
  ⟨⟨6053541202, 9663676416⟩, 30, [], 30⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6053541202 9663676416 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 5255217 (mod 8388608): B = 6054010066 (mod 9663676416), clock 30, endpoint 242707583 + 387420489 z. -/
def route411 : Chain :=
  ⟨⟨6054010066, 9663676416⟩, 30, [], 30⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6054010066 9663676416 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 5255262 (mod 8388608): B = 6054061906 (mod 9663676416), clock 30, endpoint 242709662 + 387420489 z. -/
def route412 : Chain :=
  ⟨⟨6054061906, 9663676416⟩, 30, [], 30⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6054061906 9663676416 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 5255591 (mod 8388608): B = 6054440914 (mod 9663676416), clock 30, endpoint 728174567 + 1162261467 z. -/
def route413 : Chain :=
  ⟨⟨6054440914, 9663676416⟩, 30, [], 30⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6054440914 9663676416 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 5255592 (mod 8388608): B = 6054442066 (mod 9663676416), clock 30, endpoint 80908301 + 129140163 z. -/
def route414 : Chain :=
  ⟨⟨6054442066, 9663676416⟩, 30, [], 30⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6054442066 9663676416 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 5256232 (mod 8388608): B = 6055179346 (mod 9663676416), clock 30, endpoint 728263379 + 1162261467 z. -/
def route415 : Chain :=
  ⟨⟨6055179346, 9663676416⟩, 30, [], 30⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6055179346 9663676416 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 5256906 (mod 8388608): B = 6055955794 (mod 9663676416), clock 30, endpoint 728356763 + 1162261467 z. -/
def route416 : Chain :=
  ⟨⟨6055955794, 9663676416⟩, 30, [], 30⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6055955794 9663676416 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 5257232 (mod 8388608): B = 6056331346 (mod 9663676416), clock 30, endpoint 728401931 + 1162261467 z. -/
def route417 : Chain :=
  ⟨⟨6056331346, 9663676416⟩, 30, [], 30⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6056331346 9663676416 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 5258442 (mod 8388608): B = 6057725266 (mod 9663676416), clock 30, endpoint 80952176 + 129140163 z. -/
def route418 : Chain :=
  ⟨⟨6057725266, 9663676416⟩, 30, [], 30⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6057725266 9663676416 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 5259846 (mod 8388608): B = 6059342674 (mod 9663676416), clock 30, endpoint 2186292323 + 3486784401 z. -/
def route419 : Chain :=
  ⟨⟨6059342674, 9663676416⟩, 30, [], 30⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6059342674 9663676416 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 5260058 (mod 8388608): B = 6059586898 (mod 9663676416), clock 30, endpoint 2186380439 + 3486784401 z. -/
def route420 : Chain :=
  ⟨⟨6059586898, 9663676416⟩, 30, [], 30⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6059586898 9663676416 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 5260447 (mod 8388608): B = 6060035026 (mod 9663676416), clock 30, endpoint 728847377 + 1162261467 z. -/
def route421 : Chain :=
  ⟨⟨6060035026, 9663676416⟩, 30, [], 30⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6060035026 9663676416 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 5260479 (mod 8388608): B = 6060071890 (mod 9663676416), clock 30, endpoint 26994512 + 43046721 z. -/
def route422 : Chain :=
  ⟨⟨6060071890, 9663676416⟩, 30, [], 30⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6060071890 9663676416 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 5260727 (mod 8388608): B = 6060357586 (mod 9663676416), clock 30, endpoint 242962058 + 387420489 z. -/
def route423 : Chain :=
  ⟨⟨6060357586, 9663676416⟩, 30, [], 30⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6060357586 9663676416 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 5261332 (mod 8388608): B = 6061054546 (mod 9663676416), clock 30, endpoint 728969996 + 1162261467 z. -/
def route424 : Chain :=
  ⟨⟨6061054546, 9663676416⟩, 30, [], 30⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6061054546 9663676416 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 5261913 (mod 8388608): B = 6061723858 (mod 9663676416), clock 30, endpoint 243016832 + 387420489 z. -/
def route425 : Chain :=
  ⟨⟨6061723858, 9663676416⟩, 30, [], 30⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6061723858 9663676416 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 5262203 (mod 8388608): B = 6062057938 (mod 9663676416), clock 30, endpoint 27003359 + 43046721 z. -/
def route426 : Chain :=
  ⟨⟨6062057938, 9663676416⟩, 30, [], 30⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6062057938 9663676416 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 5262370 (mod 8388608): B = 6062250322 (mod 9663676416), clock 30, endpoint 729113813 + 1162261467 z. -/
def route427 : Chain :=
  ⟨⟨6062250322, 9663676416⟩, 30, [], 30⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6062250322 9663676416 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 5262696 (mod 8388608): B = 6062625874 (mod 9663676416), clock 30, endpoint 243052994 + 387420489 z. -/
def route428 : Chain :=
  ⟨⟨6062625874, 9663676416⟩, 30, [], 30⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6062625874 9663676416 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 5262703 (mod 8388608): B = 6062633938 (mod 9663676416), clock 30, endpoint 243053318 + 387420489 z. -/
def route429 : Chain :=
  ⟨⟨6062633938, 9663676416⟩, 30, [], 30⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6062633938 9663676416 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 5263113 (mod 8388608): B = 6063106258 (mod 9663676416), clock 30, endpoint 729216758 + 1162261467 z. -/
def route430 : Chain :=
  ⟨⟨6063106258, 9663676416⟩, 30, [], 30⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6063106258 9663676416 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 5263365 (mod 8388608): B = 6063396562 (mod 9663676416), clock 30, endpoint 81027965 + 129140163 z. -/
def route431 : Chain :=
  ⟨⟨6063396562, 9663676416⟩, 30, [], 30⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6063396562 9663676416 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 5263557 (mod 8388608): B = 6063617746 (mod 9663676416), clock 30, endpoint 27010307 + 43046721 z. -/
def route432 : Chain :=
  ⟨⟨6063617746, 9663676416⟩, 30, [], 30⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6063617746 9663676416 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 5264819 (mod 8388608): B = 6065071570 (mod 9663676416), clock 30, endpoint 81050348 + 129140163 z. -/
def route433 : Chain :=
  ⟨⟨6065071570, 9663676416⟩, 30, [], 30⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6065071570 9663676416 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 5265029 (mod 8388608): B = 6065313490 (mod 9663676416), clock 30, endpoint 243160742 + 387420489 z. -/
def route434 : Chain :=
  ⟨⟨6065313490, 9663676416⟩, 30, [], 30⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6065313490 9663676416 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 5265061 (mod 8388608): B = 6065350354 (mod 9663676416), clock 30, endpoint 81054074 + 129140163 z. -/
def route435 : Chain :=
  ⟨⟨6065350354, 9663676416⟩, 30, [], 30⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6065350354 9663676416 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 5265319 (mod 8388608): B = 6065647570 (mod 9663676416), clock 30, endpoint 729522404 + 1162261467 z. -/
def route436 : Chain :=
  ⟨⟨6065647570, 9663676416⟩, 30, [], 30⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6065647570 9663676416 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 5265751 (mod 8388608): B = 6066145234 (mod 9663676416), clock 30, endpoint 27021566 + 43046721 z. -/
def route437 : Chain :=
  ⟨⟨6066145234, 9663676416⟩, 30, [], 30⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6066145234 9663676416 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 5266009 (mod 8388608): B = 6066442450 (mod 9663676416), clock 30, endpoint 243206003 + 387420489 z. -/
def route438 : Chain :=
  ⟨⟨6066442450, 9663676416⟩, 30, [], 30⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6066442450 9663676416 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 5266339 (mod 8388608): B = 6066822610 (mod 9663676416), clock 30, endpoint 81073748 + 129140163 z. -/
def route439 : Chain :=
  ⟨⟨6066822610, 9663676416⟩, 30, [], 30⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6066822610 9663676416 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 5266415 (mod 8388608): B = 6066910162 (mod 9663676416), clock 30, endpoint 81074918 + 129140163 z. -/
def route440 : Chain :=
  ⟨⟨6066910162, 9663676416⟩, 30, [], 30⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6066910162 9663676416 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 5266629 (mod 8388608): B = 6067156690 (mod 9663676416), clock 30, endpoint 729703910 + 1162261467 z. -/
def route441 : Chain :=
  ⟨⟨6067156690, 9663676416⟩, 30, [], 30⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6067156690 9663676416 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 5266655 (mod 8388608): B = 6067186642 (mod 9663676416), clock 30, endpoint 729707510 + 1162261467 z. -/
def route442 : Chain :=
  ⟨⟨6067186642, 9663676416⟩, 30, [], 30⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6067186642 9663676416 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 5267491 (mod 8388608): B = 6068149714 (mod 9663676416), clock 30, endpoint 243274448 + 387420489 z. -/
def route443 : Chain :=
  ⟨⟨6068149714, 9663676416⟩, 30, [], 30⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6068149714 9663676416 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 5267591 (mod 8388608): B = 6068264914 (mod 9663676416), clock 30, endpoint 2189511587 + 3486784401 z. -/
def route444 : Chain :=
  ⟨⟨6068264914, 9663676416⟩, 30, [], 30⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6068264914 9663676416 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 5267914 (mod 8388608): B = 6068637010 (mod 9663676416), clock 30, endpoint 729881948 + 1162261467 z. -/
def route445 : Chain :=
  ⟨⟨6068637010, 9663676416⟩, 30, [], 30⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6068637010 9663676416 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 5268117 (mod 8388608): B = 6068870866 (mod 9663676416), clock 30, endpoint 27033707 + 43046721 z. -/
def route446 : Chain :=
  ⟨⟨6068870866, 9663676416⟩, 30, [], 30⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6068870866 9663676416 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 5268250 (mod 8388608): B = 6069024082 (mod 9663676416), clock 30, endpoint 2189785502 + 3486784401 z. -/
def route447 : Chain :=
  ⟨⟨6069024082, 9663676416⟩, 30, [], 30⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6069024082 9663676416 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 5268338 (mod 8388608): B = 6069125458 (mod 9663676416), clock 30, endpoint 27034841 + 43046721 z. -/
def route448 : Chain :=
  ⟨⟨6069125458, 9663676416⟩, 30, [], 30⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6069125458 9663676416 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 5268404 (mod 8388608): B = 6069201490 (mod 9663676416), clock 30, endpoint 243316613 + 387420489 z. -/
def route449 : Chain :=
  ⟨⟨6069201490, 9663676416⟩, 30, [], 30⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6069201490 9663676416 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 5268534 (mod 8388608): B = 6069351250 (mod 9663676416), clock 30, endpoint 729967850 + 1162261467 z. -/
def route450 : Chain :=
  ⟨⟨6069351250, 9663676416⟩, 30, [], 30⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6069351250 9663676416 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 5268712 (mod 8388608): B = 6069556306 (mod 9663676416), clock 30, endpoint 729992513 + 1162261467 z. -/
def route451 : Chain :=
  ⟨⟨6069556306, 9663676416⟩, 30, [], 30⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6069556306 9663676416 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 5268730 (mod 8388608): B = 6069577042 (mod 9663676416), clock 30, endpoint 729995006 + 1162261467 z. -/
def route452 : Chain :=
  ⟨⟨6069577042, 9663676416⟩, 30, [], 30⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6069577042 9663676416 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 5268782 (mod 8388608): B = 6069636946 (mod 9663676416), clock 30, endpoint 2190006632 + 3486784401 z. -/
def route453 : Chain :=
  ⟨⟨6069636946, 9663676416⟩, 30, [], 30⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6069636946 9663676416 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 5268847 (mod 8388608): B = 6069711826 (mod 9663676416), clock 30, endpoint 81112358 + 129140163 z. -/
def route454 : Chain :=
  ⟨⟨6069711826, 9663676416⟩, 30, [], 30⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6069711826 9663676416 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 5269158 (mod 8388608): B = 6070070098 (mod 9663676416), clock 30, endpoint 81117146 + 129140163 z. -/
def route455 : Chain :=
  ⟨⟨6070070098, 9663676416⟩, 30, [], 30⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6070070098 9663676416 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 5269165 (mod 8388608): B = 6070078162 (mod 9663676416), clock 30, endpoint 81117254 + 129140163 z. -/
def route456 : Chain :=
  ⟨⟨6070078162, 9663676416⟩, 30, [], 30⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6070078162 9663676416 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 5269240 (mod 8388608): B = 6070164562 (mod 9663676416), clock 30, endpoint 243355223 + 387420489 z. -/
def route457 : Chain :=
  ⟨⟨6070164562, 9663676416⟩, 30, [], 30⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6070164562 9663676416 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 5269290 (mod 8388608): B = 6070222162 (mod 9663676416), clock 30, endpoint 6570653357 + 10460353203 z. -/
def route458 : Chain :=
  ⟨⟨6070222162, 9663676416⟩, 30, [], 30⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6070222162 9663676416 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 5269392 (mod 8388608): B = 6070339666 (mod 9663676416), clock 30, endpoint 243362243 + 387420489 z. -/
def route459 : Chain :=
  ⟨⟨6070339666, 9663676416⟩, 30, [], 30⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6070339666 9663676416 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 5269620 (mod 8388608): B = 6070602322 (mod 9663676416), clock 30, endpoint 243372773 + 387420489 z. -/
def route460 : Chain :=
  ⟨⟨6070602322, 9663676416⟩, 30, [], 30⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6070602322 9663676416 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 5269848 (mod 8388608): B = 6070864978 (mod 9663676416), clock 30, endpoint 243383303 + 387420489 z. -/
def route461 : Chain :=
  ⟨⟨6070864978, 9663676416⟩, 30, [], 30⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6070864978 9663676416 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 5269871 (mod 8388608): B = 6070891474 (mod 9663676416), clock 30, endpoint 2190459287 + 3486784401 z. -/
def route462 : Chain :=
  ⟨⟨6070891474, 9663676416⟩, 30, [], 30⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6070891474 9663676416 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 5269951 (mod 8388608): B = 6070983634 (mod 9663676416), clock 30, endpoint 730164179 + 1162261467 z. -/
def route463 : Chain :=
  ⟨⟨6070983634, 9663676416⟩, 30, [], 30⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6070983634 9663676416 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 5270202 (mod 8388608): B = 6071272786 (mod 9663676416), clock 30, endpoint 730198955 + 1162261467 z. -/
def route464 : Chain :=
  ⟨⟨6071272786, 9663676416⟩, 30, [], 30⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6071272786 9663676416 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 5270270 (mod 8388608): B = 6071351122 (mod 9663676416), clock 30, endpoint 730208378 + 1162261467 z. -/
def route465 : Chain :=
  ⟨⟨6071351122, 9663676416⟩, 30, [], 30⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6071351122 9663676416 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 5270291 (mod 8388608): B = 6071375314 (mod 9663676416), clock 30, endpoint 81134588 + 129140163 z. -/
def route466 : Chain :=
  ⟨⟨6071375314, 9663676416⟩, 30, [], 30⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6071375314 9663676416 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 5270511 (mod 8388608): B = 6071628754 (mod 9663676416), clock 30, endpoint 27045992 + 43046721 z. -/
def route467 : Chain :=
  ⟨⟨6071628754, 9663676416⟩, 30, [], 30⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6071628754 9663676416 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 5270875 (mod 8388608): B = 6072048082 (mod 9663676416), clock 30, endpoint 81143579 + 129140163 z. -/
def route468 : Chain :=
  ⟨⟨6072048082, 9663676416⟩, 30, [], 30⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6072048082 9663676416 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 5271391 (mod 8388608): B = 6072642514 (mod 9663676416), clock 30, endpoint 243454565 + 387420489 z. -/
def route469 : Chain :=
  ⟨⟨6072642514, 9663676416⟩, 30, [], 30⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6072642514 9663676416 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 5271542 (mod 8388608): B = 6072816466 (mod 9663676416), clock 30, endpoint 730384616 + 1162261467 z. -/
def route470 : Chain :=
  ⟨⟨6072816466, 9663676416⟩, 30, [], 30⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6072816466 9663676416 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 5272472 (mod 8388608): B = 6073887826 (mod 9663676416), clock 30, endpoint 730513469 + 1162261467 z. -/
def route471 : Chain :=
  ⟨⟨6073887826, 9663676416⟩, 30, [], 30⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6073887826 9663676416 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 5272830 (mod 8388608): B = 6074300242 (mod 9663676416), clock 30, endpoint 81173675 + 129140163 z. -/
def route472 : Chain :=
  ⟨⟨6074300242, 9663676416⟩, 30, [], 30⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6074300242 9663676416 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 5273080 (mod 8388608): B = 6074588242 (mod 9663676416), clock 30, endpoint 730597709 + 1162261467 z. -/
def route473 : Chain :=
  ⟨⟨6074588242, 9663676416⟩, 30, [], 30⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6074588242 9663676416 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 5273118 (mod 8388608): B = 6074632018 (mod 9663676416), clock 30, endpoint 730602974 + 1162261467 z. -/
def route474 : Chain :=
  ⟨⟨6074632018, 9663676416⟩, 30, [], 30⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6074632018 9663676416 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 5273474 (mod 8388608): B = 6075042130 (mod 9663676416), clock 30, endpoint 2191956896 + 3486784401 z. -/
def route475 : Chain :=
  ⟨⟨6075042130, 9663676416⟩, 30, [], 30⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6075042130 9663676416 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 5273550 (mod 8388608): B = 6075129682 (mod 9663676416), clock 30, endpoint 2191988486 + 3486784401 z. -/
def route476 : Chain :=
  ⟨⟨6075129682, 9663676416⟩, 30, [], 30⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6075129682 9663676416 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 5274039 (mod 8388608): B = 6075693010 (mod 9663676416), clock 30, endpoint 2192191742 + 3486784401 z. -/
def route477 : Chain :=
  ⟨⟨6075693010, 9663676416⟩, 30, [], 30⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6075693010 9663676416 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 5274309 (mod 8388608): B = 6076004050 (mod 9663676416), clock 30, endpoint 81196445 + 129140163 z. -/
def route478 : Chain :=
  ⟨⟨6076004050, 9663676416⟩, 30, [], 30⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6076004050 9663676416 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 5274367 (mod 8388608): B = 6076070866 (mod 9663676416), clock 30, endpoint 6576984236 + 10460353203 z. -/
def route479 : Chain :=
  ⟨⟨6076070866, 9663676416⟩, 30, [], 30⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6076070866 9663676416 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 5274438 (mod 8388608): B = 6076152658 (mod 9663676416), clock 30, endpoint 243595289 + 387420489 z. -/
def route480 : Chain :=
  ⟨⟨6076152658, 9663676416⟩, 30, [], 30⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6076152658 9663676416 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 5274494 (mod 8388608): B = 6076217170 (mod 9663676416), clock 30, endpoint 27066431 + 43046721 z. -/
def route481 : Chain :=
  ⟨⟨6076217170, 9663676416⟩, 30, [], 30⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6076217170 9663676416 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 5274559 (mod 8388608): B = 6076292050 (mod 9663676416), clock 30, endpoint 243600878 + 387420489 z. -/
def route482 : Chain :=
  ⟨⟨6076292050, 9663676416⟩, 30, [], 30⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6076292050 9663676416 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 5274576 (mod 8388608): B = 6076311634 (mod 9663676416), clock 30, endpoint 2192414951 + 3486784401 z. -/
def route483 : Chain :=
  ⟨⟨6076311634, 9663676416⟩, 30, [], 30⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6076311634 9663676416 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 5274662 (mod 8388608): B = 6076410706 (mod 9663676416), clock 30, endpoint 2192450696 + 3486784401 z. -/
def route484 : Chain :=
  ⟨⟨6076410706, 9663676416⟩, 30, [], 30⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6076410706 9663676416 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 5275571 (mod 8388608): B = 6077457874 (mod 9663676416), clock 30, endpoint 243647615 + 387420489 z. -/
def route485 : Chain :=
  ⟨⟨6077457874, 9663676416⟩, 30, [], 30⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6077457874 9663676416 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 5276561 (mod 8388608): B = 6078598354 (mod 9663676416), clock 30, endpoint 81231113 + 129140163 z. -/
def route486 : Chain :=
  ⟨⟨6078598354, 9663676416⟩, 30, [], 30⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6078598354 9663676416 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 5276901 (mod 8388608): B = 6078990034 (mod 9663676416), clock 30, endpoint 243709040 + 387420489 z. -/
def route487 : Chain :=
  ⟨⟨6078990034, 9663676416⟩, 30, [], 30⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6078990034 9663676416 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 5276913 (mod 8388608): B = 6079003858 (mod 9663676416), clock 30, endpoint 731128781 + 1162261467 z. -/
def route488 : Chain :=
  ⟨⟨6079003858, 9663676416⟩, 30, [], 30⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6079003858 9663676416 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 5277240 (mod 8388608): B = 6079380562 (mod 9663676416), clock 30, endpoint 731174087 + 1162261467 z. -/
def route489 : Chain :=
  ⟨⟨6079380562, 9663676416⟩, 30, [], 30⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6079380562 9663676416 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 5277582 (mod 8388608): B = 6079774546 (mod 9663676416), clock 30, endpoint 731221472 + 1162261467 z. -/
def route490 : Chain :=
  ⟨⟨6079774546, 9663676416⟩, 30, [], 30⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6079774546 9663676416 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 5277669 (mod 8388608): B = 6079874770 (mod 9663676416), clock 30, endpoint 243744509 + 387420489 z. -/
def route491 : Chain :=
  ⟨⟨6079874770, 9663676416⟩, 30, [], 30⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6079874770 9663676416 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 5278001 (mod 8388608): B = 6080257234 (mod 9663676416), clock 30, endpoint 243759842 + 387420489 z. -/
def route492 : Chain :=
  ⟨⟨6080257234, 9663676416⟩, 30, [], 30⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6080257234 9663676416 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 5278033 (mod 8388608): B = 6080294098 (mod 9663676416), clock 30, endpoint 731283959 + 1162261467 z. -/
def route493 : Chain :=
  ⟨⟨6080294098, 9663676416⟩, 30, [], 30⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6080294098 9663676416 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 5278167 (mod 8388608): B = 6080448466 (mod 9663676416), clock 30, endpoint 731302526 + 1162261467 z. -/
def route494 : Chain :=
  ⟨⟨6080448466, 9663676416⟩, 30, [], 30⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6080448466 9663676416 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 5278494 (mod 8388608): B = 6080825170 (mod 9663676416), clock 30, endpoint 731347832 + 1162261467 z. -/
def route495 : Chain :=
  ⟨⟨6080825170, 9663676416⟩, 30, [], 30⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6080825170 9663676416 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 5278528 (mod 8388608): B = 6080864338 (mod 9663676416), clock 30, endpoint 243784181 + 387420489 z. -/
def route496 : Chain :=
  ⟨⟨6080864338, 9663676416⟩, 30, [], 30⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6080864338 9663676416 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 5278722 (mod 8388608): B = 6081087826 (mod 9663676416), clock 30, endpoint 731379422 + 1162261467 z. -/
def route497 : Chain :=
  ⟨⟨6081087826, 9663676416⟩, 30, [], 30⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6081087826 9663676416 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 5278885 (mod 8388608): B = 6081275602 (mod 9663676416), clock 30, endpoint 243800669 + 387420489 z. -/
def route498 : Chain :=
  ⟨⟨6081275602, 9663676416⟩, 30, [], 30⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6081275602 9663676416 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 5279022 (mod 8388608): B = 6081433426 (mod 9663676416), clock 30, endpoint 243806996 + 387420489 z. -/
def route499 : Chain :=
  ⟨⟨6081433426, 9663676416⟩, 30, [], 30⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6081433426 9663676416 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 5279151 (mod 8388608): B = 6081582034 (mod 9663676416), clock 30, endpoint 243812954 + 387420489 z. -/
def route500 : Chain :=
  ⟨⟨6081582034, 9663676416⟩, 30, [], 30⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6081582034 9663676416 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 5279639 (mod 8388608): B = 6082144210 (mod 9663676416), clock 30, endpoint 81278498 + 129140163 z. -/
def route501 : Chain :=
  ⟨⟨6082144210, 9663676416⟩, 30, [], 30⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6082144210 9663676416 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 5280934 (mod 8388608): B = 6083636050 (mod 9663676416), clock 30, endpoint 6585173093 + 10460353203 z. -/
def route502 : Chain :=
  ⟨⟨6083636050, 9663676416⟩, 30, [], 30⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6083636050 9663676416 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 5280941 (mod 8388608): B = 6083644114 (mod 9663676416), clock 30, endpoint 731686871 + 1162261467 z. -/
def route503 : Chain :=
  ⟨⟨6083644114, 9663676416⟩, 30, [], 30⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6083644114 9663676416 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 5281112 (mod 8388608): B = 6083841106 (mod 9663676416), clock 30, endpoint 243903521 + 387420489 z. -/
def route504 : Chain :=
  ⟨⟨6083841106, 9663676416⟩, 30, [], 30⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6083841106 9663676416 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 5281319 (mod 8388608): B = 6084079570 (mod 9663676416), clock 30, endpoint 731739242 + 1162261467 z. -/
def route505 : Chain :=
  ⟨⟨6084079570, 9663676416⟩, 30, [], 30⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6084079570 9663676416 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 5281798 (mod 8388608): B = 6084631378 (mod 9663676416), clock 30, endpoint 81311735 + 129140163 z. -/
def route506 : Chain :=
  ⟨⟨6084631378, 9663676416⟩, 30, [], 30⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6084631378 9663676416 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 5281943 (mod 8388608): B = 6084798418 (mod 9663676416), clock 30, endpoint 81313967 + 129140163 z. -/
def route507 : Chain :=
  ⟨⟨6084798418, 9663676416⟩, 30, [], 30⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6084798418 9663676416 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 5282921 (mod 8388608): B = 6085925074 (mod 9663676416), clock 30, endpoint 243987068 + 387420489 z. -/
def route508 : Chain :=
  ⟨⟨6085925074, 9663676416⟩, 30, [], 30⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6085925074 9663676416 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 5283256 (mod 8388608): B = 6086310994 (mod 9663676416), clock 30, endpoint 2196022853 + 3486784401 z. -/
def route509 : Chain :=
  ⟨⟨6086310994, 9663676416⟩, 30, [], 30⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6086310994 9663676416 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 5283264 (mod 8388608): B = 6086320210 (mod 9663676416), clock 30, endpoint 732008726 + 1162261467 z. -/
def route510 : Chain :=
  ⟨⟨6086320210, 9663676416⟩, 30, [], 30⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6086320210 9663676416 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 5283278 (mod 8388608): B = 6086336338 (mod 9663676416), clock 30, endpoint 244003556 + 387420489 z. -/
def route511 : Chain :=
  ⟨⟨6086336338, 9663676416⟩, 30, [], 30⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6086336338 9663676416 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 5283375 (mod 8388608): B = 6086448082 (mod 9663676416), clock 30, endpoint 2196072317 + 3486784401 z. -/
def route512 : Chain :=
  ⟨⟨6086448082, 9663676416⟩, 30, [], 30⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6086448082 9663676416 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 5283817 (mod 8388608): B = 6086957266 (mod 9663676416), clock 30, endpoint 732085346 + 1162261467 z. -/
def route513 : Chain :=
  ⟨⟨6086957266, 9663676416⟩, 30, [], 30⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6086957266 9663676416 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 5283949 (mod 8388608): B = 6087109330 (mod 9663676416), clock 30, endpoint 27114950 + 43046721 z. -/
def route514 : Chain :=
  ⟨⟨6087109330, 9663676416⟩, 30, [], 30⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6087109330 9663676416 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 5284366 (mod 8388608): B = 6087589714 (mod 9663676416), clock 30, endpoint 732161411 + 1162261467 z. -/
def route515 : Chain :=
  ⟨⟨6087589714, 9663676416⟩, 30, [], 30⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6087589714 9663676416 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 5284467 (mod 8388608): B = 6087706066 (mod 9663676416), clock 30, endpoint 2196526214 + 3486784401 z. -/
def route516 : Chain :=
  ⟨⟨6087706066, 9663676416⟩, 30, [], 30⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6087706066 9663676416 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 5284658 (mod 8388608): B = 6087926098 (mod 9663676416), clock 30, endpoint 732201869 + 1162261467 z. -/
def route517 : Chain :=
  ⟨⟨6087926098, 9663676416⟩, 30, [], 30⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6087926098 9663676416 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 5284679 (mod 8388608): B = 6087950290 (mod 9663676416), clock 30, endpoint 81356087 + 129140163 z. -/
def route518 : Chain :=
  ⟨⟨6087950290, 9663676416⟩, 30, [], 30⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6087950290 9663676416 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 5284692 (mod 8388608): B = 6087965266 (mod 9663676416), clock 30, endpoint 244068860 + 387420489 z. -/
def route519 : Chain :=
  ⟨⟨6087965266, 9663676416⟩, 30, [], 30⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6087965266 9663676416 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 5284880 (mod 8388608): B = 6088181842 (mod 9663676416), clock 30, endpoint 2196697880 + 3486784401 z. -/
def route520 : Chain :=
  ⟨⟨6088181842, 9663676416⟩, 30, [], 30⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6088181842 9663676416 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 5284990 (mod 8388608): B = 6088308562 (mod 9663676416), clock 30, endpoint 81360875 + 129140163 z. -/
def route521 : Chain :=
  ⟨⟨6088308562, 9663676416⟩, 30, [], 30⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6088308562 9663676416 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 5285224 (mod 8388608): B = 6088578130 (mod 9663676416), clock 30, endpoint 244093430 + 387420489 z. -/
def route522 : Chain :=
  ⟨⟨6088578130, 9663676416⟩, 30, [], 30⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6088578130 9663676416 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 5285330 (mod 8388608): B = 6088700242 (mod 9663676416), clock 30, endpoint 244098326 + 387420489 z. -/
def route523 : Chain :=
  ⟨⟨6088700242, 9663676416⟩, 30, [], 30⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6088700242 9663676416 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 5285528 (mod 8388608): B = 6088928338 (mod 9663676416), clock 30, endpoint 244107470 + 387420489 z. -/
def route524 : Chain :=
  ⟨⟨6088928338, 9663676416⟩, 30, [], 30⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6088928338 9663676416 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 5285653 (mod 8388608): B = 6089072338 (mod 9663676416), clock 30, endpoint 732339731 + 1162261467 z. -/
def route525 : Chain :=
  ⟨⟨6089072338, 9663676416⟩, 30, [], 30⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6089072338 9663676416 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 5285703 (mod 8388608): B = 6089129938 (mod 9663676416), clock 30, endpoint 2197039970 + 3486784401 z. -/
def route526 : Chain :=
  ⟨⟨6089129938, 9663676416⟩, 30, [], 30⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6089129938 9663676416 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 5285874 (mod 8388608): B = 6089326930 (mod 9663676416), clock 30, endpoint 732370349 + 1162261467 z. -/
def route527 : Chain :=
  ⟨⟨6089326930, 9663676416⟩, 30, [], 30⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6089326930 9663676416 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 5286326 (mod 8388608): B = 6089847634 (mod 9663676416), clock 30, endpoint 244144325 + 387420489 z. -/
def route528 : Chain :=
  ⟨⟨6089847634, 9663676416⟩, 30, [], 30⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6089847634 9663676416 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 5286679 (mod 8388608): B = 6090254290 (mod 9663676416), clock 30, endpoint 732481886 + 1162261467 z. -/
def route529 : Chain :=
  ⟨⟨6090254290, 9663676416⟩, 30, [], 30⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6090254290 9663676416 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 5288054 (mod 8388608): B = 6091838290 (mod 9663676416), clock 30, endpoint 81408044 + 129140163 z. -/
def route530 : Chain :=
  ⟨⟨6091838290, 9663676416⟩, 30, [], 30⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6091838290 9663676416 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 5288152 (mod 8388608): B = 6091951186 (mod 9663676416), clock 30, endpoint 732685970 + 1162261467 z. -/
def route531 : Chain :=
  ⟨⟨6091951186, 9663676416⟩, 30, [], 30⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6091951186 9663676416 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 5288266 (mod 8388608): B = 6092082514 (mod 9663676416), clock 30, endpoint 732701765 + 1162261467 z. -/
def route532 : Chain :=
  ⟨⟨6092082514, 9663676416⟩, 30, [], 30⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6092082514 9663676416 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 5288496 (mod 8388608): B = 6092347474 (mod 9663676416), clock 30, endpoint 732733634 + 1162261467 z. -/
def route533 : Chain :=
  ⟨⟨6092347474, 9663676416⟩, 30, [], 30⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6092347474 9663676416 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 5289080 (mod 8388608): B = 6093020242 (mod 9663676416), clock 30, endpoint 81423839 + 129140163 z. -/
def route534 : Chain :=
  ⟨⟨6093020242, 9663676416⟩, 30, [], 30⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6093020242 9663676416 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 5290104 (mod 8388608): B = 6094199890 (mod 9663676416), clock 30, endpoint 2198869274 + 3486784401 z. -/
def route535 : Chain :=
  ⟨⟨6094199890, 9663676416⟩, 30, [], 30⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6094199890 9663676416 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 5290309 (mod 8388608): B = 6094436050 (mod 9663676416), clock 30, endpoint 9049196 + 14348907 z. -/
def route536 : Chain :=
  ⟨⟨6094436050, 9663676416⟩, 30, [], 30⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6094436050 9663676416 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 5290324 (mod 8388608): B = 6094453330 (mod 9663676416), clock 30, endpoint 244328969 + 387420489 z. -/
def route537 : Chain :=
  ⟨⟨6094453330, 9663676416⟩, 30, [], 30⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6094453330 9663676416 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 5290719 (mod 8388608): B = 6094908370 (mod 9663676416), clock 30, endpoint 244347212 + 387420489 z. -/
def route538 : Chain :=
  ⟨⟨6094908370, 9663676416⟩, 30, [], 30⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6094908370 9663676416 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 5290898 (mod 8388608): B = 6095114578 (mod 9663676416), clock 30, endpoint 2199199304 + 3486784401 z. -/
def route539 : Chain :=
  ⟨⟨6095114578, 9663676416⟩, 30, [], 30⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6095114578 9663676416 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 5291056 (mod 8388608): B = 6095296594 (mod 9663676416), clock 30, endpoint 81454259 + 129140163 z. -/
def route540 : Chain :=
  ⟨⟨6095296594, 9663676416⟩, 30, [], 30⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6095296594 9663676416 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 5292209 (mod 8388608): B = 6096624850 (mod 9663676416), clock 30, endpoint 244416026 + 387420489 z. -/
def route541 : Chain :=
  ⟨⟨6096624850, 9663676416⟩, 30, [], 30⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6096624850 9663676416 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 5292225 (mod 8388608): B = 6096643282 (mod 9663676416), clock 30, endpoint 733250294 + 1162261467 z. -/
def route542 : Chain :=
  ⟨⟨6096643282, 9663676416⟩, 30, [], 30⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6096643282 9663676416 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 5292391 (mod 8388608): B = 6096834514 (mod 9663676416), clock 30, endpoint 244424432 + 387420489 z. -/
def route543 : Chain :=
  ⟨⟨6096834514, 9663676416⟩, 30, [], 30⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6096834514 9663676416 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 5292703 (mod 8388608): B = 6097193938 (mod 9663676416), clock 30, endpoint 244438841 + 387420489 z. -/
def route544 : Chain :=
  ⟨⟨6097193938, 9663676416⟩, 30, [], 30⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6097193938 9663676416 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 5292817 (mod 8388608): B = 6097325266 (mod 9663676416), clock 30, endpoint 244444106 + 387420489 z. -/
def route545 : Chain :=
  ⟨⟨6097325266, 9663676416⟩, 30, [], 30⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6097325266 9663676416 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 5292887 (mod 8388608): B = 6097405906 (mod 9663676416), clock 30, endpoint 733342016 + 1162261467 z. -/
def route546 : Chain :=
  ⟨⟨6097405906, 9663676416⟩, 30, [], 30⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6097405906 9663676416 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 5293075 (mod 8388608): B = 6097622482 (mod 9663676416), clock 30, endpoint 244456022 + 387420489 z. -/
def route547 : Chain :=
  ⟨⟨6097622482, 9663676416⟩, 30, [], 30⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6097622482 9663676416 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 5293315 (mod 8388608): B = 6097898962 (mod 9663676416), clock 30, endpoint 733401317 + 1162261467 z. -/
def route548 : Chain :=
  ⟨⟨6097898962, 9663676416⟩, 30, [], 30⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6097898962 9663676416 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 5293566 (mod 8388608): B = 6098188114 (mod 9663676416), clock 30, endpoint 733436093 + 1162261467 z. -/
def route549 : Chain :=
  ⟨⟨6098188114, 9663676416⟩, 30, [], 30⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6098188114 9663676416 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 5293751 (mod 8388608): B = 6098401234 (mod 9663676416), clock 30, endpoint 733461725 + 1162261467 z. -/
def route550 : Chain :=
  ⟨⟨6098401234, 9663676416⟩, 30, [], 30⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6098401234 9663676416 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 5294430 (mod 8388608): B = 6099183442 (mod 9663676416), clock 30, endpoint 733555802 + 1162261467 z. -/
def route551 : Chain :=
  ⟨⟨6099183442, 9663676416⟩, 30, [], 30⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6099183442 9663676416 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 5294630 (mod 8388608): B = 6099413842 (mod 9663676416), clock 30, endpoint 733583513 + 1162261467 z. -/
def route552 : Chain :=
  ⟨⟨6099413842, 9663676416⟩, 30, [], 30⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6099413842 9663676416 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 5294911 (mod 8388608): B = 6099737554 (mod 9663676416), clock 30, endpoint 733622447 + 1162261467 z. -/
def route553 : Chain :=
  ⟨⟨6099737554, 9663676416⟩, 30, [], 30⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6099737554 9663676416 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 5295677 (mod 8388608): B = 6100619986 (mod 9663676416), clock 30, endpoint 27175133 + 43046721 z. -/
def route554 : Chain :=
  ⟨⟨6100619986, 9663676416⟩, 30, [], 30⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6100619986 9663676416 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 5295699 (mod 8388608): B = 6100645330 (mod 9663676416), clock 30, endpoint 81525737 + 129140163 z. -/
def route555 : Chain :=
  ⟨⟨6100645330, 9663676416⟩, 30, [], 30⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6100645330 9663676416 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 5296089 (mod 8388608): B = 6101094610 (mod 9663676416), clock 30, endpoint 733785662 + 1162261467 z. -/
def route556 : Chain :=
  ⟨⟨6101094610, 9663676416⟩, 30, [], 30⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6101094610 9663676416 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 5296146 (mod 8388608): B = 6101160274 (mod 9663676416), clock 30, endpoint 244597853 + 387420489 z. -/
def route557 : Chain :=
  ⟨⟨6101160274, 9663676416⟩, 30, [], 30⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6101160274 9663676416 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 5296389 (mod 8388608): B = 6101440210 (mod 9663676416), clock 30, endpoint 27178787 + 43046721 z. -/
def route558 : Chain :=
  ⟨⟨6101440210, 9663676416⟩, 30, [], 30⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6101440210 9663676416 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 5296543 (mod 8388608): B = 6101617618 (mod 9663676416), clock 30, endpoint 733848563 + 1162261467 z. -/
def route559 : Chain :=
  ⟨⟨6101617618, 9663676416⟩, 30, [], 30⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6101617618 9663676416 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 5296895 (mod 8388608): B = 6102023122 (mod 9663676416), clock 30, endpoint 733897334 + 1162261467 z. -/
def route560 : Chain :=
  ⟨⟨6102023122, 9663676416⟩, 30, [], 30⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6102023122 9663676416 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 5297703 (mod 8388608): B = 6102953938 (mod 9663676416), clock 30, endpoint 2202027851 + 3486784401 z. -/
def route561 : Chain :=
  ⟨⟨6102953938, 9663676416⟩, 30, [], 30⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6102953938 9663676416 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 5297921 (mod 8388608): B = 6103205074 (mod 9663676416), clock 30, endpoint 734039489 + 1162261467 z. -/
def route562 : Chain :=
  ⟨⟨6103205074, 9663676416⟩, 30, [], 30⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6103205074 9663676416 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 5298003 (mod 8388608): B = 6103299538 (mod 9663676416), clock 30, endpoint 81561206 + 129140163 z. -/
def route563 : Chain :=
  ⟨⟨6103299538, 9663676416⟩, 30, [], 30⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6103299538 9663676416 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 5298041 (mod 8388608): B = 6103343314 (mod 9663676416), clock 30, endpoint 27187265 + 43046721 z. -/
def route564 : Chain :=
  ⟨⟨6103343314, 9663676416⟩, 30, [], 30⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6103343314 9663676416 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 5298307 (mod 8388608): B = 6103649746 (mod 9663676416), clock 30, endpoint 81565886 + 129140163 z. -/
def route565 : Chain :=
  ⟨⟨6103649746, 9663676416⟩, 30, [], 30⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6103649746 9663676416 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 5298464 (mod 8388608): B = 6103830610 (mod 9663676416), clock 30, endpoint 244704908 + 387420489 z. -/
def route566 : Chain :=
  ⟨⟨6103830610, 9663676416⟩, 30, [], 30⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6103830610 9663676416 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 5298538 (mod 8388608): B = 6103915858 (mod 9663676416), clock 30, endpoint 2202374924 + 3486784401 z. -/
def route567 : Chain :=
  ⟨⟨6103915858, 9663676416⟩, 30, [], 30⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6103915858 9663676416 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 5299029 (mod 8388608): B = 6104481490 (mod 9663676416), clock 30, endpoint 81577001 + 129140163 z. -/
def route568 : Chain :=
  ⟨⟨6104481490, 9663676416⟩, 30, [], 30⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6104481490 9663676416 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 5299155 (mod 8388608): B = 6104626642 (mod 9663676416), clock 30, endpoint 244736822 + 387420489 z. -/
def route569 : Chain :=
  ⟨⟨6104626642, 9663676416⟩, 30, [], 30⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6104626642 9663676416 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 5299210 (mod 8388608): B = 6104690002 (mod 9663676416), clock 30, endpoint 734218082 + 1162261467 z. -/
def route570 : Chain :=
  ⟨⟨6104690002, 9663676416⟩, 30, [], 30⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6104690002 9663676416 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 5299806 (mod 8388608): B = 6105376594 (mod 9663676416), clock 30, endpoint 734300660 + 1162261467 z. -/
def route571 : Chain :=
  ⟨⟨6105376594, 9663676416⟩, 30, [], 30⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6105376594 9663676416 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 5299856 (mod 8388608): B = 6105434194 (mod 9663676416), clock 30, endpoint 734307587 + 1162261467 z. -/
def route572 : Chain :=
  ⟨⟨6105434194, 9663676416⟩, 30, [], 30⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6105434194 9663676416 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 5300375 (mod 8388608): B = 6106032082 (mod 9663676416), clock 30, endpoint 2203138487 + 3486784401 z. -/
def route573 : Chain :=
  ⟨⟨6106032082, 9663676416⟩, 30, [], 30⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6106032082 9663676416 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 5300376 (mod 8388608): B = 6106033234 (mod 9663676416), clock 30, endpoint 734379635 + 1162261467 z. -/
def route574 : Chain :=
  ⟨⟨6106033234, 9663676416⟩, 30, [], 30⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6106033234 9663676416 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 5300459 (mod 8388608): B = 6106128850 (mod 9663676416), clock 30, endpoint 734391137 + 1162261467 z. -/
def route575 : Chain :=
  ⟨⟨6106128850, 9663676416⟩, 30, [], 30⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6106128850 9663676416 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 5300478 (mod 8388608): B = 6106150738 (mod 9663676416), clock 30, endpoint 244797923 + 387420489 z. -/
def route576 : Chain :=
  ⟨⟨6106150738, 9663676416⟩, 30, [], 30⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6106150738 9663676416 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 5300637 (mod 8388608): B = 6106333906 (mod 9663676416), clock 30, endpoint 244805267 + 387420489 z. -/
def route577 : Chain :=
  ⟨⟨6106333906, 9663676416⟩, 30, [], 30⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6106333906 9663676416 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 5301048 (mod 8388608): B = 6106807378 (mod 9663676416), clock 30, endpoint 244824248 + 387420489 z. -/
def route578 : Chain :=
  ⟨⟨6106807378, 9663676416⟩, 30, [], 30⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6106807378 9663676416 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 5301056 (mod 8388608): B = 6106816594 (mod 9663676416), clock 30, endpoint 244824617 + 387420489 z. -/
def route579 : Chain :=
  ⟨⟨6106816594, 9663676416⟩, 30, [], 30⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6106816594 9663676416 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 5301149 (mod 8388608): B = 6106923730 (mod 9663676416), clock 30, endpoint 27203213 + 43046721 z. -/
def route580 : Chain :=
  ⟨⟨6106923730, 9663676416⟩, 30, [], 30⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6106923730 9663676416 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 5301423 (mod 8388608): B = 6107239378 (mod 9663676416), clock 30, endpoint 81613856 + 129140163 z. -/
def route581 : Chain :=
  ⟨⟨6107239378, 9663676416⟩, 30, [], 30⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6107239378 9663676416 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 5301440 (mod 8388608): B = 6107258962 (mod 9663676416), clock 30, endpoint 2203581161 + 3486784401 z. -/
def route582 : Chain :=
  ⟨⟨6107258962, 9663676416⟩, 30, [], 30⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6107258962 9663676416 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 5301701 (mod 8388608): B = 6107559634 (mod 9663676416), clock 30, endpoint 734563217 + 1162261467 z. -/
def route583 : Chain :=
  ⟨⟨6107559634, 9663676416⟩, 30, [], 30⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6107559634 9663676416 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 5301706 (mod 8388608): B = 6107565394 (mod 9663676416), clock 30, endpoint 734563910 + 1162261467 z. -/
def route584 : Chain :=
  ⟨⟨6107565394, 9663676416⟩, 30, [], 30⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6107565394 9663676416 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 5301919 (mod 8388608): B = 6107810770 (mod 9663676416), clock 30, endpoint 734593421 + 1162261467 z. -/
def route585 : Chain :=
  ⟨⟨6107810770, 9663676416⟩, 30, [], 30⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6107810770 9663676416 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 5302011 (mod 8388608): B = 6107916754 (mod 9663676416), clock 30, endpoint 81622910 + 129140163 z. -/
def route586 : Chain :=
  ⟨⟨6107916754, 9663676416⟩, 30, [], 30⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6107916754 9663676416 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 5302094 (mod 8388608): B = 6108012370 (mod 9663676416), clock 30, endpoint 734617667 + 1162261467 z. -/
def route587 : Chain :=
  ⟨⟨6108012370, 9663676416⟩, 30, [], 30⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6108012370 9663676416 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 5302511 (mod 8388608): B = 6108492754 (mod 9663676416), clock 30, endpoint 734675447 + 1162261467 z. -/
def route588 : Chain :=
  ⟨⟨6108492754, 9663676416⟩, 30, [], 30⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6108492754 9663676416 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 5302575 (mod 8388608): B = 6108566482 (mod 9663676416), clock 30, endpoint 244894772 + 387420489 z. -/
def route589 : Chain :=
  ⟨⟨6108566482, 9663676416⟩, 30, [], 30⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6108566482 9663676416 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 5302598 (mod 8388608): B = 6108592978 (mod 9663676416), clock 30, endpoint 734687498 + 1162261467 z. -/
def route590 : Chain :=
  ⟨⟨6108592978, 9663676416⟩, 30, [], 30⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6108592978 9663676416 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 5303102 (mod 8388608): B = 6109173586 (mod 9663676416), clock 30, endpoint 81639704 + 129140163 z. -/
def route591 : Chain :=
  ⟨⟨6109173586, 9663676416⟩, 30, [], 30⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6109173586 9663676416 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 5303126 (mod 8388608): B = 6109201234 (mod 9663676416), clock 30, endpoint 81640073 + 129140163 z. -/
def route592 : Chain :=
  ⟨⟨6109201234, 9663676416⟩, 30, [], 30⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6109201234 9663676416 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 5303163 (mod 8388608): B = 6109243858 (mod 9663676416), clock 30, endpoint 9071183 + 14348907 z. -/
def route593 : Chain :=
  ⟨⟨6109243858, 9663676416⟩, 30, [], 30⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6109243858 9663676416 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 5303315 (mod 8388608): B = 6109418962 (mod 9663676416), clock 30, endpoint 734786840 + 1162261467 z. -/
def route594 : Chain :=
  ⟨⟨6109418962, 9663676416⟩, 30, [], 30⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6109418962 9663676416 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 5303792 (mod 8388608): B = 6109968466 (mod 9663676416), clock 30, endpoint 27216776 + 43046721 z. -/
def route595 : Chain :=
  ⟨⟨6109968466, 9663676416⟩, 30, [], 30⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6109968466 9663676416 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 5304152 (mod 8388608): B = 6110383186 (mod 9663676416), clock 30, endpoint 81655868 + 129140163 z. -/
def route596 : Chain :=
  ⟨⟨6110383186, 9663676416⟩, 30, [], 30⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6110383186 9663676416 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 5304250 (mod 8388608): B = 6110496082 (mod 9663676416), clock 30, endpoint 734916386 + 1162261467 z. -/
def route597 : Chain :=
  ⟨⟨6110496082, 9663676416⟩, 30, [], 30⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6110496082 9663676416 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 5304423 (mod 8388608): B = 6110695378 (mod 9663676416), clock 30, endpoint 244980119 + 387420489 z. -/
def route598 : Chain :=
  ⟨⟨6110695378, 9663676416⟩, 30, [], 30⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6110695378 9663676416 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 5304597 (mod 8388608): B = 6110895826 (mod 9663676416), clock 30, endpoint 27220907 + 43046721 z. -/
def route599 : Chain :=
  ⟨⟨6110895826, 9663676416⟩, 30, [], 30⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6110895826 9663676416 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 5304689 (mod 8388608): B = 6111001810 (mod 9663676416), clock 30, endpoint 244992404 + 387420489 z. -/
def route600 : Chain :=
  ⟨⟨6111001810, 9663676416⟩, 30, [], 30⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6111001810 9663676416 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 5304706 (mod 8388608): B = 6111021394 (mod 9663676416), clock 30, endpoint 734979566 + 1162261467 z. -/
def route601 : Chain :=
  ⟨⟨6111021394, 9663676416⟩, 30, [], 30⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6111021394 9663676416 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 5305064 (mod 8388608): B = 6111433810 (mod 9663676416), clock 30, endpoint 81669908 + 129140163 z. -/
def route602 : Chain :=
  ⟨⟨6111433810, 9663676416⟩, 30, [], 30⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6111433810 9663676416 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 5305140 (mod 8388608): B = 6111521362 (mod 9663676416), clock 30, endpoint 81671078 + 129140163 z. -/
def route603 : Chain :=
  ⟨⟨6111521362, 9663676416⟩, 30, [], 30⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6111521362 9663676416 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 5305406 (mod 8388608): B = 6111827794 (mod 9663676416), clock 30, endpoint 81675173 + 129140163 z. -/
def route604 : Chain :=
  ⟨⟨6111827794, 9663676416⟩, 30, [], 30⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6111827794 9663676416 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 5305703 (mod 8388608): B = 6112169938 (mod 9663676416), clock 30, endpoint 2205353108 + 3486784401 z. -/
def route605 : Chain :=
  ⟨⟨6112169938, 9663676416⟩, 30, [], 30⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6112169938 9663676416 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 5306387 (mod 8388608): B = 6112957906 (mod 9663676416), clock 30, endpoint 2205637418 + 3486784401 z. -/
def route606 : Chain :=
  ⟨⟨6112957906, 9663676416⟩, 30, [], 30⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6112957906 9663676416 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 5306610 (mod 8388608): B = 6113214802 (mod 9663676416), clock 30, endpoint 2205730109 + 3486784401 z. -/
def route607 : Chain :=
  ⟨⟨6113214802, 9663676416⟩, 30, [], 30⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6113214802 9663676416 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 5306622 (mod 8388608): B = 6113228626 (mod 9663676416), clock 30, endpoint 81693893 + 129140163 z. -/
def route608 : Chain :=
  ⟨⟨6113228626, 9663676416⟩, 30, [], 30⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6113228626 9663676416 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 5306963 (mod 8388608): B = 6113621458 (mod 9663676416), clock 30, endpoint 27233048 + 43046721 z. -/
def route609 : Chain :=
  ⟨⟨6113621458, 9663676416⟩, 30, [], 30⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6113621458 9663676416 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 5307000 (mod 8388608): B = 6113664082 (mod 9663676416), clock 30, endpoint 2205892217 + 3486784401 z. -/
def route610 : Chain :=
  ⟨⟨6113664082, 9663676416⟩, 30, [], 30⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6113664082 9663676416 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 5307121 (mod 8388608): B = 6113803474 (mod 9663676416), clock 30, endpoint 245104724 + 387420489 z. -/
def route611 : Chain :=
  ⟨⟨6113803474, 9663676416⟩, 30, [], 30⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6113803474 9663676416 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 5307184 (mod 8388608): B = 6113876050 (mod 9663676416), clock 30, endpoint 27234182 + 43046721 z. -/
def route612 : Chain :=
  ⟨⟨6113876050, 9663676416⟩, 30, [], 30⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6113876050 9663676416 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 5307299 (mod 8388608): B = 6114008530 (mod 9663676416), clock 30, endpoint 735338837 + 1162261467 z. -/
def route613 : Chain :=
  ⟨⟨6114008530, 9663676416⟩, 30, [], 30⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6114008530 9663676416 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 5307889 (mod 8388608): B = 6114688210 (mod 9663676416), clock 30, endpoint 245140193 + 387420489 z. -/
def route614 : Chain :=
  ⟨⟨6114688210, 9663676416⟩, 30, [], 30⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6114688210 9663676416 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 5308007 (mod 8388608): B = 6114824146 (mod 9663676416), clock 30, endpoint 735436928 + 1162261467 z. -/
def route615 : Chain :=
  ⟨⟨6114824146, 9663676416⟩, 30, [], 30⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6114824146 9663676416 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 5308111 (mod 8388608): B = 6114943954 (mod 9663676416), clock 30, endpoint 81716816 + 129140163 z. -/
def route616 : Chain :=
  ⟨⟨6114943954, 9663676416⟩, 30, [], 30⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6114943954 9663676416 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 5308463 (mod 8388608): B = 6115349458 (mod 9663676416), clock 30, endpoint 735500108 + 1162261467 z. -/
def route617 : Chain :=
  ⟨⟨6115349458, 9663676416⟩, 30, [], 30⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6115349458 9663676416 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 5309054 (mod 8388608): B = 6116030290 (mod 9663676416), clock 30, endpoint 2206745975 + 3486784401 z. -/
def route618 : Chain :=
  ⟨⟨6116030290, 9663676416⟩, 30, [], 30⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6116030290 9663676416 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 5309398 (mod 8388608): B = 6116426578 (mod 9663676416), clock 30, endpoint 735629654 + 1162261467 z. -/
def route619 : Chain :=
  ⟨⟨6116426578, 9663676416⟩, 30, [], 30⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6116426578 9663676416 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 5309447 (mod 8388608): B = 6116483026 (mod 9663676416), clock 30, endpoint 245212148 + 387420489 z. -/
def route620 : Chain :=
  ⟨⟨6116483026, 9663676416⟩, 30, [], 30⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6116483026 9663676416 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 5309489 (mod 8388608): B = 6116531410 (mod 9663676416), clock 30, endpoint 735642263 + 1162261467 z. -/
def route621 : Chain :=
  ⟨⟨6116531410, 9663676416⟩, 30, [], 30⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6116531410 9663676416 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 5309599 (mod 8388608): B = 6116658130 (mod 9663676416), clock 30, endpoint 245219168 + 387420489 z. -/
def route622 : Chain :=
  ⟨⟨6116658130, 9663676416⟩, 30, [], 30⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6116658130 9663676416 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 5310001 (mod 8388608): B = 6117121234 (mod 9663676416), clock 30, endpoint 735713201 + 1162261467 z. -/
def route623 : Chain :=
  ⟨⟨6117121234, 9663676416⟩, 30, [], 30⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6117121234 9663676416 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 5310131 (mod 8388608): B = 6117270994 (mod 9663676416), clock 30, endpoint 245243738 + 387420489 z. -/
def route624 : Chain :=
  ⟨⟨6117270994, 9663676416⟩, 30, [], 30⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6117270994 9663676416 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 5310162 (mod 8388608): B = 6117306706 (mod 9663676416), clock 30, endpoint 2207206523 + 3486784401 z. -/
def route625 : Chain :=
  ⟨⟨6117306706, 9663676416⟩, 30, [], 30⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6117306706 9663676416 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 5310287 (mod 8388608): B = 6117450706 (mod 9663676416), clock 30, endpoint 735752828 + 1162261467 z. -/
def route626 : Chain :=
  ⟨⟨6117450706, 9663676416⟩, 30, [], 30⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6117450706 9663676416 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 5310310 (mod 8388608): B = 6117477202 (mod 9663676416), clock 30, endpoint 735756014 + 1162261467 z. -/
def route627 : Chain :=
  ⟨⟨6117477202, 9663676416⟩, 30, [], 30⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6117477202 9663676416 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 5310329 (mod 8388608): B = 6117499090 (mod 9663676416), clock 30, endpoint 9083441 + 14348907 z. -/
def route628 : Chain :=
  ⟨⟨6117499090, 9663676416⟩, 30, [], 30⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6117499090 9663676416 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 5310359 (mod 8388608): B = 6117533650 (mod 9663676416), clock 30, endpoint 245254268 + 387420489 z. -/
def route629 : Chain :=
  ⟨⟨6117533650, 9663676416⟩, 30, [], 30⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6117533650 9663676416 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 5310420 (mod 8388608): B = 6117603922 (mod 9663676416), clock 30, endpoint 245257085 + 387420489 z. -/
def route630 : Chain :=
  ⟨⟨6117603922, 9663676416⟩, 30, [], 30⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6117603922 9663676416 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 5310705 (mod 8388608): B = 6117932242 (mod 9663676416), clock 30, endpoint 735810743 + 1162261467 z. -/
def route631 : Chain :=
  ⟨⟨6117932242, 9663676416⟩, 30, [], 30⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6117932242 9663676416 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 5310777 (mod 8388608): B = 6118015186 (mod 9663676416), clock 30, endpoint 245273573 + 387420489 z. -/
def route632 : Chain :=
  ⟨⟨6118015186, 9663676416⟩, 30, [], 30⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6118015186 9663676416 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 5311022 (mod 8388608): B = 6118297426 (mod 9663676416), clock 30, endpoint 735854663 + 1162261467 z. -/
def route633 : Chain :=
  ⟨⟨6118297426, 9663676416⟩, 30, [], 30⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6118297426 9663676416 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 5311159 (mod 8388608): B = 6118455250 (mod 9663676416), clock 30, endpoint 6622862798 + 10460353203 z. -/
def route634 : Chain :=
  ⟨⟨6118455250, 9663676416⟩, 30, [], 30⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6118455250 9663676416 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 5311288 (mod 8388608): B = 6118603858 (mod 9663676416), clock 30, endpoint 735891518 + 1162261467 z. -/
def route635 : Chain :=
  ⟨⟨6118603858, 9663676416⟩, 30, [], 30⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6118603858 9663676416 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 5311303 (mod 8388608): B = 6118621138 (mod 9663676416), clock 30, endpoint 81765956 + 129140163 z. -/
def route636 : Chain :=
  ⟨⟨6118621138, 9663676416⟩, 30, [], 30⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6118621138 9663676416 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 5311813 (mod 8388608): B = 6119208658 (mod 9663676416), clock 30, endpoint 9085979 + 14348907 z. -/
def route637 : Chain :=
  ⟨⟨6119208658, 9663676416⟩, 30, [], 30⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6119208658 9663676416 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 5311966 (mod 8388608): B = 6119384914 (mod 9663676416), clock 30, endpoint 735985460 + 1162261467 z. -/
def route638 : Chain :=
  ⟨⟨6119384914, 9663676416⟩, 30, [], 30⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6119384914 9663676416 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 5312831 (mod 8388608): B = 6120381394 (mod 9663676416), clock 30, endpoint 736105304 + 1162261467 z. -/
def route639 : Chain :=
  ⟨⟨6120381394, 9663676416⟩, 30, [], 30⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6120381394 9663676416 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 5312981 (mod 8388608): B = 6120554194 (mod 9663676416), clock 30, endpoint 245375363 + 387420489 z. -/
def route640 : Chain :=
  ⟨⟨6120554194, 9663676416⟩, 30, [], 30⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6120554194 9663676416 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 5313037 (mod 8388608): B = 6120618706 (mod 9663676416), clock 30, endpoint 81792650 + 129140163 z. -/
def route641 : Chain :=
  ⟨⟨6120618706, 9663676416⟩, 30, [], 30⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6120618706 9663676416 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 5313287 (mod 8388608): B = 6120906706 (mod 9663676416), clock 30, endpoint 736168484 + 1162261467 z. -/
def route642 : Chain :=
  ⟨⟨6120906706, 9663676416⟩, 30, [], 30⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6120906706 9663676416 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 5313385 (mod 8388608): B = 6121019602 (mod 9663676416), clock 30, endpoint 736182062 + 1162261467 z. -/
def route643 : Chain :=
  ⟨⟨6121019602, 9663676416⟩, 30, [], 30⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6121019602 9663676416 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 5313783 (mod 8388608): B = 6121478098 (mod 9663676416), clock 30, endpoint 736237208 + 1162261467 z. -/
def route644 : Chain :=
  ⟨⟨6121478098, 9663676416⟩, 30, [], 30⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6121478098 9663676416 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 5314366 (mod 8388608): B = 6122149714 (mod 9663676416), clock 30, endpoint 27271037 + 43046721 z. -/
def route645 : Chain :=
  ⟨⟨6122149714, 9663676416⟩, 30, [], 30⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6122149714 9663676416 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 5315407 (mod 8388608): B = 6123348946 (mod 9663676416), clock 30, endpoint 81829136 + 129140163 z. -/
def route646 : Chain :=
  ⟨⟨6123348946, 9663676416⟩, 30, [], 30⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6123348946 9663676416 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 5316030 (mod 8388608): B = 6124066642 (mod 9663676416), clock 30, endpoint 736548533 + 1162261467 z. -/
def route647 : Chain :=
  ⟨⟨6124066642, 9663676416⟩, 30, [], 30⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6124066642 9663676416 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 5316404 (mod 8388608): B = 6124497490 (mod 9663676416), clock 30, endpoint 27281495 + 43046721 z. -/
def route648 : Chain :=
  ⟨⟨6124497490, 9663676416⟩, 30, [], 30⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6124497490 9663676416 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 5316455 (mod 8388608): B = 6124556242 (mod 9663676416), clock 30, endpoint 2209822256 + 3486784401 z. -/
def route649 : Chain :=
  ⟨⟨6124556242, 9663676416⟩, 30, [], 30⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6124556242 9663676416 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 5316530 (mod 8388608): B = 6124642642 (mod 9663676416), clock 30, endpoint 736617809 + 1162261467 z. -/
def route650 : Chain :=
  ⟨⟨6124642642, 9663676416⟩, 30, [], 30⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6124642642 9663676416 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 5316647 (mod 8388608): B = 6124777426 (mod 9663676416), clock 30, endpoint 2209902059 + 3486784401 z. -/
def route651 : Chain :=
  ⟨⟨6124777426, 9663676416⟩, 30, [], 30⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6124777426 9663676416 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 5316663 (mod 8388608): B = 6124795858 (mod 9663676416), clock 30, endpoint 2209908710 + 3486784401 z. -/
def route652 : Chain :=
  ⟨⟨6124795858, 9663676416⟩, 30, [], 30⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6124795858 9663676416 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 5316918 (mod 8388608): B = 6125089618 (mod 9663676416), clock 30, endpoint 245557190 + 387420489 z. -/
def route653 : Chain :=
  ⟨⟨6125089618, 9663676416⟩, 30, [], 30⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6125089618 9663676416 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 5316981 (mod 8388608): B = 6125162194 (mod 9663676416), clock 30, endpoint 27284456 + 43046721 z. -/
def route654 : Chain :=
  ⟨⟨6125162194, 9663676416⟩, 30, [], 30⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6125162194 9663676416 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 5317139 (mod 8388608): B = 6125344210 (mod 9663676416), clock 30, endpoint 2210106566 + 3486784401 z. -/
def route655 : Chain :=
  ⟨⟨6125344210, 9663676416⟩, 30, [], 30⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6125344210 9663676416 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 5317230 (mod 8388608): B = 6125449042 (mod 9663676416), clock 30, endpoint 245571599 + 387420489 z. -/
def route656 : Chain :=
  ⟨⟨6125449042, 9663676416⟩, 30, [], 30⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6125449042 9663676416 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 5317255 (mod 8388608): B = 6125477842 (mod 9663676416), clock 30, endpoint 81857585 + 129140163 z. -/
def route657 : Chain :=
  ⟨⟨6125477842, 9663676416⟩, 30, [], 30⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6125477842 9663676416 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 5317381 (mod 8388608): B = 6125622994 (mod 9663676416), clock 30, endpoint 245578574 + 387420489 z. -/
def route658 : Chain :=
  ⟨⟨6125622994, 9663676416⟩, 30, [], 30⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6125622994 9663676416 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 5317686 (mod 8388608): B = 6125974354 (mod 9663676416), clock 30, endpoint 245592659 + 387420489 z. -/
def route659 : Chain :=
  ⟨⟨6125974354, 9663676416⟩, 30, [], 30⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6125974354 9663676416 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 5317711 (mod 8388608): B = 6126003154 (mod 9663676416), clock 30, endpoint 81864605 + 129140163 z. -/
def route660 : Chain :=
  ⟨⟨6126003154, 9663676416⟩, 30, [], 30⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6126003154 9663676416 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 5318040 (mod 8388608): B = 6126382162 (mod 9663676416), clock 30, endpoint 736827023 + 1162261467 z. -/
def route661 : Chain :=
  ⟨⟨6126382162, 9663676416⟩, 30, [], 30⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6126382162 9663676416 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 5319069 (mod 8388608): B = 6127567570 (mod 9663676416), clock 30, endpoint 81885512 + 129140163 z. -/
def route662 : Chain :=
  ⟨⟨6127567570, 9663676416⟩, 30, [], 30⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6127567570 9663676416 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 5319422 (mod 8388608): B = 6127974226 (mod 9663676416), clock 30, endpoint 2211055508 + 3486784401 z. -/
def route663 : Chain :=
  ⟨⟨6127974226, 9663676416⟩, 30, [], 30⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6127974226 9663676416 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 5319930 (mod 8388608): B = 6128559442 (mod 9663676416), clock 30, endpoint 737088887 + 1162261467 z. -/
def route664 : Chain :=
  ⟨⟨6128559442, 9663676416⟩, 30, [], 30⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6128559442 9663676416 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 5319935 (mod 8388608): B = 6128565202 (mod 9663676416), clock 30, endpoint 737089580 + 1162261467 z. -/
def route665 : Chain :=
  ⟨⟨6128565202, 9663676416⟩, 30, [], 30⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6128565202 9663676416 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 5319946 (mod 8388608): B = 6128577874 (mod 9663676416), clock 30, endpoint 81899012 + 129140163 z. -/
def route666 : Chain :=
  ⟨⟨6128577874, 9663676416⟩, 30, [], 30⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6128577874 9663676416 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 5320598 (mod 8388608): B = 6129328978 (mod 9663676416), clock 30, endpoint 737181440 + 1162261467 z. -/
def route667 : Chain :=
  ⟨⟨6129328978, 9663676416⟩, 30, [], 30⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6129328978 9663676416 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 5320680 (mod 8388608): B = 6129423442 (mod 9663676416), clock 30, endpoint 245730935 + 387420489 z. -/
def route668 : Chain :=
  ⟨⟨6129423442, 9663676416⟩, 30, [], 30⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6129423442 9663676416 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 5320690 (mod 8388608): B = 6129434962 (mod 9663676416), clock 30, endpoint 737194187 + 1162261467 z. -/
def route669 : Chain :=
  ⟨⟨6129434962, 9663676416⟩, 30, [], 30⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6129434962 9663676416 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 5320848 (mod 8388608): B = 6129616978 (mod 9663676416), clock 30, endpoint 245738693 + 387420489 z. -/
def route670 : Chain :=
  ⟨⟨6129616978, 9663676416⟩, 30, [], 30⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6129616978 9663676416 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 5321090 (mod 8388608): B = 6129895762 (mod 9663676416), clock 30, endpoint 2211748823 + 3486784401 z. -/
def route671 : Chain :=
  ⟨⟨6129895762, 9663676416⟩, 30, [], 30⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6129895762 9663676416 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 5321535 (mod 8388608): B = 6130408402 (mod 9663676416), clock 30, endpoint 2211933791 + 3486784401 z. -/
def route672 : Chain :=
  ⟨⟨6130408402, 9663676416⟩, 30, [], 30⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6130408402 9663676416 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 5321670 (mod 8388608): B = 6130563922 (mod 9663676416), clock 30, endpoint 81925553 + 129140163 z. -/
def route673 : Chain :=
  ⟨⟨6130563922, 9663676416⟩, 30, [], 30⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6130563922 9663676416 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 5321706 (mod 8388608): B = 6130605394 (mod 9663676416), clock 30, endpoint 737334956 + 1162261467 z. -/
def route674 : Chain :=
  ⟨⟨6130605394, 9663676416⟩, 30, [], 30⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6130605394 9663676416 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 5321797 (mod 8388608): B = 6130710226 (mod 9663676416), clock 30, endpoint 27309170 + 43046721 z. -/
def route675 : Chain :=
  ⟨⟨6130710226, 9663676416⟩, 30, [], 30⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6130710226 9663676416 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 5321863 (mod 8388608): B = 6130786258 (mod 9663676416), clock 30, endpoint 6636210383 + 10460353203 z. -/
def route676 : Chain :=
  ⟨⟨6130786258, 9663676416⟩, 30, [], 30⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6130786258 9663676416 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 5321988 (mod 8388608): B = 6130930258 (mod 9663676416), clock 30, endpoint 245791343 + 387420489 z. -/
def route677 : Chain :=
  ⟨⟨6130930258, 9663676416⟩, 30, [], 30⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6130930258 9663676416 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 5322231 (mod 8388608): B = 6131210194 (mod 9663676416), clock 30, endpoint 245802566 + 387420489 z. -/
def route678 : Chain :=
  ⟨⟨6131210194, 9663676416⟩, 30, [], 30⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6131210194 9663676416 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 5322442 (mod 8388608): B = 6131453266 (mod 9663676416), clock 30, endpoint 2212310792 + 3486784401 z. -/
def route679 : Chain :=
  ⟨⟨6131453266, 9663676416⟩, 30, [], 30⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6131453266 9663676416 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 5323302 (mod 8388608): B = 6132443986 (mod 9663676416), clock 30, endpoint 245852030 + 387420489 z. -/
def route680 : Chain :=
  ⟨⟨6132443986, 9663676416⟩, 30, [], 30⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6132443986 9663676416 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 5324055 (mod 8388608): B = 6133311442 (mod 9663676416), clock 30, endpoint 245886806 + 387420489 z. -/
def route681 : Chain :=
  ⟨⟨6133311442, 9663676416⟩, 30, [], 30⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6133311442 9663676416 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 5324399 (mod 8388608): B = 6133707730 (mod 9663676416), clock 30, endpoint 81967565 + 129140163 z. -/
def route682 : Chain :=
  ⟨⟨6133707730, 9663676416⟩, 30, [], 30⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6133707730 9663676416 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 5324481 (mod 8388608): B = 6133802194 (mod 9663676416), clock 30, endpoint 245906480 + 387420489 z. -/
def route683 : Chain :=
  ⟨⟨6133802194, 9663676416⟩, 30, [], 30⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6133802194 9663676416 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 5325112 (mod 8388608): B = 6134529106 (mod 9663676416), clock 30, endpoint 2213420600 + 3486784401 z. -/
def route684 : Chain :=
  ⟨⟨6134529106, 9663676416⟩, 30, [], 30⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6134529106 9663676416 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 5325496 (mod 8388608): B = 6134971474 (mod 9663676416), clock 30, endpoint 737860070 + 1162261467 z. -/
def route685 : Chain :=
  ⟨⟨6134971474, 9663676416⟩, 30, [], 30⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6134971474 9663676416 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 5325742 (mod 8388608): B = 6135254866 (mod 9663676416), clock 30, endpoint 6641047379 + 10460353203 z. -/
def route686 : Chain :=
  ⟨⟨6135254866, 9663676416⟩, 30, [], 30⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6135254866 9663676416 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 5325871 (mod 8388608): B = 6135403474 (mod 9663676416), clock 30, endpoint 737912027 + 1162261467 z. -/
def route687 : Chain :=
  ⟨⟨6135403474, 9663676416⟩, 30, [], 30⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6135403474 9663676416 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 5325876 (mod 8388608): B = 6135409234 (mod 9663676416), clock 30, endpoint 737912720 + 1162261467 z. -/
def route688 : Chain :=
  ⟨⟨6135409234, 9663676416⟩, 30, [], 30⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6135409234 9663676416 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 5326905 (mod 8388608): B = 6136594642 (mod 9663676416), clock 30, endpoint 246018431 + 387420489 z. -/
def route689 : Chain :=
  ⟨⟨6136594642, 9663676416⟩, 30, [], 30⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6136594642 9663676416 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 5326974 (mod 8388608): B = 6136674130 (mod 9663676416), clock 30, endpoint 246021617 + 387420489 z. -/
def route690 : Chain :=
  ⟨⟨6136674130, 9663676416⟩, 30, [], 30⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6136674130 9663676416 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 5327027 (mod 8388608): B = 6136735186 (mod 9663676416), clock 30, endpoint 246024065 + 387420489 z. -/
def route691 : Chain :=
  ⟨⟨6136735186, 9663676416⟩, 30, [], 30⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6136735186 9663676416 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 5328019 (mod 8388608): B = 6137877970 (mod 9663676416), clock 30, endpoint 738209639 + 1162261467 z. -/
def route692 : Chain :=
  ⟨⟨6137877970, 9663676416⟩, 30, [], 30⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6137877970 9663676416 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 5329027 (mod 8388608): B = 6139039186 (mod 9663676416), clock 30, endpoint 738349298 + 1162261467 z. -/
def route693 : Chain :=
  ⟨⟨6139039186, 9663676416⟩, 30, [], 30⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6139039186 9663676416 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 5330586 (mod 8388608): B = 6140835154 (mod 9663676416), clock 30, endpoint 738565301 + 1162261467 z. -/
def route694 : Chain :=
  ⟨⟨6140835154, 9663676416⟩, 30, [], 30⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6140835154 9663676416 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 5330693 (mod 8388608): B = 6140958418 (mod 9663676416), clock 30, endpoint 82064459 + 129140163 z. -/
def route695 : Chain :=
  ⟨⟨6140958418, 9663676416⟩, 30, [], 30⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6140958418 9663676416 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 5330759 (mod 8388608): B = 6141034450 (mod 9663676416), clock 30, endpoint 246196424 + 387420489 z. -/
def route696 : Chain :=
  ⟨⟨6141034450, 9663676416⟩, 30, [], 30⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6141034450 9663676416 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 5331009 (mod 8388608): B = 6141322450 (mod 9663676416), clock 30, endpoint 738623909 + 1162261467 z. -/
def route697 : Chain :=
  ⟨⟨6141322450, 9663676416⟩, 30, [], 30⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6141322450 9663676416 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 5331360 (mod 8388608): B = 6141726802 (mod 9663676416), clock 30, endpoint 2216017622 + 3486784401 z. -/
def route698 : Chain :=
  ⟨⟨6141726802, 9663676416⟩, 30, [], 30⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6141726802 9663676416 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 5331458 (mod 8388608): B = 6141839698 (mod 9663676416), clock 30, endpoint 246228707 + 387420489 z. -/
def route699 : Chain :=
  ⟨⟨6141839698, 9663676416⟩, 30, [], 30⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6141839698 9663676416 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 5331603 (mod 8388608): B = 6142006738 (mod 9663676416), clock 30, endpoint 2216118629 + 3486784401 z. -/
def route700 : Chain :=
  ⟨⟨6142006738, 9663676416⟩, 30, [], 30⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6142006738 9663676416 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 5331688 (mod 8388608): B = 6142104658 (mod 9663676416), clock 30, endpoint 82079777 + 129140163 z. -/
def route701 : Chain :=
  ⟨⟨6142104658, 9663676416⟩, 30, [], 30⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6142104658 9663676416 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 5331698 (mod 8388608): B = 6142116178 (mod 9663676416), clock 30, endpoint 738719372 + 1162261467 z. -/
def route702 : Chain :=
  ⟨⟨6142116178, 9663676416⟩, 30, [], 30⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6142116178 9663676416 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 5331731 (mod 8388608): B = 6142154194 (mod 9663676416), clock 30, endpoint 246241316 + 387420489 z. -/
def route703 : Chain :=
  ⟨⟨6142154194, 9663676416⟩, 30, [], 30⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6142154194 9663676416 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 5331800 (mod 8388608): B = 6142233682 (mod 9663676416), clock 30, endpoint 246244502 + 387420489 z. -/
def route704 : Chain :=
  ⟨⟨6142233682, 9663676416⟩, 30, [], 30⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6142233682 9663676416 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 5331845 (mod 8388608): B = 6142285522 (mod 9663676416), clock 30, endpoint 246246581 + 387420489 z. -/
def route705 : Chain :=
  ⟨⟨6142285522, 9663676416⟩, 30, [], 30⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6142285522 9663676416 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 5331926 (mod 8388608): B = 6142378834 (mod 9663676416), clock 30, endpoint 738750962 + 1162261467 z. -/
def route706 : Chain :=
  ⟨⟨6142378834, 9663676416⟩, 30, [], 30⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6142378834 9663676416 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 5332568 (mod 8388608): B = 6143118418 (mod 9663676416), clock 30, endpoint 246279971 + 387420489 z. -/
def route707 : Chain :=
  ⟨⟨6143118418, 9663676416⟩, 30, [], 30⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6143118418 9663676416 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 5332802 (mod 8388608): B = 6143387986 (mod 9663676416), clock 30, endpoint 738872333 + 1162261467 z. -/
def route708 : Chain :=
  ⟨⟨6143387986, 9663676416⟩, 30, [], 30⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6143387986 9663676416 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 5332807 (mod 8388608): B = 6143393746 (mod 9663676416), clock 30, endpoint 738873029 + 1162261467 z. -/
def route709 : Chain :=
  ⟨⟨6143393746, 9663676416⟩, 30, [], 30⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6143393746 9663676416 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 5332818 (mod 8388608): B = 6143406418 (mod 9663676416), clock 30, endpoint 738874550 + 1162261467 z. -/
def route710 : Chain :=
  ⟨⟨6143406418, 9663676416⟩, 30, [], 30⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6143406418 9663676416 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 5332838 (mod 8388608): B = 6143429458 (mod 9663676416), clock 30, endpoint 738877322 + 1162261467 z. -/
def route711 : Chain :=
  ⟨⟨6143429458, 9663676416⟩, 30, [], 30⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6143429458 9663676416 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 5332948 (mod 8388608): B = 6143556178 (mod 9663676416), clock 30, endpoint 246297521 + 387420489 z. -/
def route712 : Chain :=
  ⟨⟨6143556178, 9663676416⟩, 30, [], 30⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6143556178 9663676416 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 5333839 (mod 8388608): B = 6144582610 (mod 9663676416), clock 30, endpoint 27370964 + 43046721 z. -/
def route713 : Chain :=
  ⟨⟨6144582610, 9663676416⟩, 30, [], 30⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6144582610 9663676416 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 5334039 (mod 8388608): B = 6144813010 (mod 9663676416), clock 30, endpoint 739043723 + 1162261467 z. -/
def route714 : Chain :=
  ⟨⟨6144813010, 9663676416⟩, 30, [], 30⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6144813010 9663676416 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 5335026 (mod 8388608): B = 6145950034 (mod 9663676416), clock 30, endpoint 2217541421 + 3486784401 z. -/
def route715 : Chain :=
  ⟨⟨6145950034, 9663676416⟩, 30, [], 30⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6145950034 9663676416 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 5335126 (mod 8388608): B = 6146065234 (mod 9663676416), clock 30, endpoint 739194329 + 1162261467 z. -/
def route716 : Chain :=
  ⟨⟨6146065234, 9663676416⟩, 30, [], 30⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6146065234 9663676416 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 5335207 (mod 8388608): B = 6146158546 (mod 9663676416), clock 30, endpoint 739205552 + 1162261467 z. -/
def route717 : Chain :=
  ⟨⟨6146158546, 9663676416⟩, 30, [], 30⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6146158546 9663676416 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 5335696 (mod 8388608): B = 6146721874 (mod 9663676416), clock 30, endpoint 739273304 + 1162261467 z. -/
def route718 : Chain :=
  ⟨⟨6146721874, 9663676416⟩, 30, [], 30⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6146721874 9663676416 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 5335792 (mod 8388608): B = 6146832466 (mod 9663676416), clock 30, endpoint 82142957 + 129140163 z. -/
def route719 : Chain :=
  ⟨⟨6146832466, 9663676416⟩, 30, [], 30⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6146832466 9663676416 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 5335816 (mod 8388608): B = 6146860114 (mod 9663676416), clock 30, endpoint 82143326 + 129140163 z. -/
def route720 : Chain :=
  ⟨⟨6146860114, 9663676416⟩, 30, [], 30⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6146860114 9663676416 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 5336142 (mod 8388608): B = 6147235666 (mod 9663676416), clock 30, endpoint 739335098 + 1162261467 z. -/
def route721 : Chain :=
  ⟨⟨6147235666, 9663676416⟩, 30, [], 30⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6147235666 9663676416 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 5336522 (mod 8388608): B = 6147673426 (mod 9663676416), clock 30, endpoint 739387748 + 1162261467 z. -/
def route722 : Chain :=
  ⟨⟨6147673426, 9663676416⟩, 30, [], 30⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6147673426 9663676416 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 5337022 (mod 8388608): B = 6148249426 (mod 9663676416), clock 30, endpoint 246485675 + 387420489 z. -/
def route723 : Chain :=
  ⟨⟨6148249426, 9663676416⟩, 30, [], 30⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6148249426 9663676416 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 5337239 (mod 8388608): B = 6148499410 (mod 9663676416), clock 30, endpoint 6655383812 + 10460353203 z. -/
def route724 : Chain :=
  ⟨⟨6148499410, 9663676416⟩, 30, [], 30⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6148499410 9663676416 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 5337486 (mod 8388608): B = 6148783954 (mod 9663676416), clock 30, endpoint 2218563938 + 3486784401 z. -/
def route725 : Chain :=
  ⟨⟨6148783954, 9663676416⟩, 30, [], 30⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6148783954 9663676416 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 5338030 (mod 8388608): B = 6149410642 (mod 9663676416), clock 30, endpoint 2218790054 + 3486784401 z. -/
def route726 : Chain :=
  ⟨⟨6149410642, 9663676416⟩, 30, [], 30⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6149410642 9663676416 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 5338063 (mod 8388608): B = 6149448658 (mod 9663676416), clock 30, endpoint 246533753 + 387420489 z. -/
def route727 : Chain :=
  ⟨⟨6149448658, 9663676416⟩, 30, [], 30⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6149448658 9663676416 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 5338322 (mod 8388608): B = 6149747026 (mod 9663676416), clock 30, endpoint 2218911428 + 3486784401 z. -/
def route728 : Chain :=
  ⟨⟨6149747026, 9663676416⟩, 30, [], 30⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6149747026 9663676416 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 5338633 (mod 8388608): B = 6150105298 (mod 9663676416), clock 30, endpoint 246560078 + 387420489 z. -/
def route729 : Chain :=
  ⟨⟨6150105298, 9663676416⟩, 30, [], 30⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6150105298 9663676416 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 5338894 (mod 8388608): B = 6150405970 (mod 9663676416), clock 30, endpoint 82190711 + 129140163 z. -/
def route730 : Chain :=
  ⟨⟨6150405970, 9663676416⟩, 30, [], 30⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6150405970 9663676416 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 5339241 (mod 8388608): B = 6150805714 (mod 9663676416), clock 30, endpoint 246588158 + 387420489 z. -/
def route731 : Chain :=
  ⟨⟨6150805714, 9663676416⟩, 30, [], 30⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6150805714 9663676416 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 5339462 (mod 8388608): B = 6151060306 (mod 9663676416), clock 30, endpoint 2219385278 + 3486784401 z. -/
def route732 : Chain :=
  ⟨⟨6151060306, 9663676416⟩, 30, [], 30⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6151060306 9663676416 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 5339569 (mod 8388608): B = 6151183570 (mod 9663676416), clock 30, endpoint 739809917 + 1162261467 z. -/
def route733 : Chain :=
  ⟨⟨6151183570, 9663676416⟩, 30, [], 30⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6151183570 9663676416 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 5339590 (mod 8388608): B = 6151207762 (mod 9663676416), clock 30, endpoint 246604277 + 387420489 z. -/
def route734 : Chain :=
  ⟨⟨6151207762, 9663676416⟩, 30, [], 30⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6151207762 9663676416 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 5339887 (mod 8388608): B = 6151549906 (mod 9663676416), clock 30, endpoint 246617993 + 387420489 z. -/
def route735 : Chain :=
  ⟨⟨6151549906, 9663676416⟩, 30, [], 30⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6151549906 9663676416 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 5340003 (mod 8388608): B = 6151683538 (mod 9663676416), clock 30, endpoint 82207784 + 129140163 z. -/
def route736 : Chain :=
  ⟨⟨6151683538, 9663676416⟩, 30, [], 30⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6151683538 9663676416 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 5340095 (mod 8388608): B = 6151789522 (mod 9663676416), clock 30, endpoint 27403067 + 43046721 z. -/
def route737 : Chain :=
  ⟨⟨6151789522, 9663676416⟩, 30, [], 30⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6151789522 9663676416 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 5340231 (mod 8388608): B = 6151946194 (mod 9663676416), clock 30, endpoint 82211294 + 129140163 z. -/
def route738 : Chain :=
  ⟨⟨6151946194, 9663676416⟩, 30, [], 30⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6151946194 9663676416 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 5340573 (mod 8388608): B = 6152340178 (mod 9663676416), clock 30, endpoint 82216559 + 129140163 z. -/
def route739 : Chain :=
  ⟨⟨6152340178, 9663676416⟩, 30, [], 30⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6152340178 9663676416 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 5340883 (mod 8388608): B = 6152697298 (mod 9663676416), clock 30, endpoint 246663992 + 387420489 z. -/
def route740 : Chain :=
  ⟨⟨6152697298, 9663676416⟩, 30, [], 30⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6152697298 9663676416 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 5340910 (mod 8388608): B = 6152728402 (mod 9663676416), clock 30, endpoint 739995716 + 1162261467 z. -/
def route741 : Chain :=
  ⟨⟨6152728402, 9663676416⟩, 30, [], 30⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6152728402 9663676416 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 5340915 (mod 8388608): B = 6152734162 (mod 9663676416), clock 30, endpoint 82221824 + 129140163 z. -/
def route742 : Chain :=
  ⟨⟨6152734162, 9663676416⟩, 30, [], 30⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6152734162 9663676416 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 5341039 (mod 8388608): B = 6152877010 (mod 9663676416), clock 30, endpoint 740013590 + 1162261467 z. -/
def route743 : Chain :=
  ⟨⟨6152877010, 9663676416⟩, 30, [], 30⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6152877010 9663676416 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 5341442 (mod 8388608): B = 6153341266 (mod 9663676416), clock 30, endpoint 740069426 + 1162261467 z. -/
def route744 : Chain :=
  ⟨⟨6153341266, 9663676416⟩, 30, [], 30⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6153341266 9663676416 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 5341784 (mod 8388608): B = 6153735250 (mod 9663676416), clock 30, endpoint 740116811 + 1162261467 z. -/
def route745 : Chain :=
  ⟨⟨6153735250, 9663676416⟩, 30, [], 30⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6153735250 9663676416 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 5341826 (mod 8388608): B = 6153783634 (mod 9663676416), clock 30, endpoint 2220367889 + 3486784401 z. -/
def route746 : Chain :=
  ⟨⟨6153783634, 9663676416⟩, 30, [], 30⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6153783634 9663676416 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 5342168 (mod 8388608): B = 6154177618 (mod 9663676416), clock 30, endpoint 2220510044 + 3486784401 z. -/
def route747 : Chain :=
  ⟨⟨6154177618, 9663676416⟩, 30, [], 30⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6154177618 9663676416 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 5342213 (mod 8388608): B = 6154229458 (mod 9663676416), clock 30, endpoint 246725417 + 387420489 z. -/
def route748 : Chain :=
  ⟨⟨6154229458, 9663676416⟩, 30, [], 30⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6154229458 9663676416 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 5342631 (mod 8388608): B = 6154710994 (mod 9663676416), clock 30, endpoint 246744722 + 387420489 z. -/
def route749 : Chain :=
  ⟨⟨6154710994, 9663676416⟩, 30, [], 30⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6154710994 9663676416 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 5342917 (mod 8388608): B = 6155040466 (mod 9663676416), clock 30, endpoint 246757934 + 387420489 z. -/
def route750 : Chain :=
  ⟨⟨6155040466, 9663676416⟩, 30, [], 30⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6155040466 9663676416 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 5343425 (mod 8388608): B = 6155625682 (mod 9663676416), clock 30, endpoint 740344175 + 1162261467 z. -/
def route751 : Chain :=
  ⟨⟨6155625682, 9663676416⟩, 30, [], 30⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6155625682 9663676416 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 5343903 (mod 8388608): B = 6156176338 (mod 9663676416), clock 30, endpoint 82267823 + 129140163 z. -/
def route752 : Chain :=
  ⟨⟨6156176338, 9663676416⟩, 30, [], 30⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6156176338 9663676416 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 5344391 (mod 8388608): B = 6156738514 (mod 9663676416), clock 30, endpoint 740478017 + 1162261467 z. -/
def route753 : Chain :=
  ⟨⟨6156738514, 9663676416⟩, 30, [], 30⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6156738514 9663676416 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 5344421 (mod 8388608): B = 6156773074 (mod 9663676416), clock 30, endpoint 740482175 + 1162261467 z. -/
def route754 : Chain :=
  ⟨⟨6156773074, 9663676416⟩, 30, [], 30⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6156773074 9663676416 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 5345169 (mod 8388608): B = 6157634770 (mod 9663676416), clock 30, endpoint 246861938 + 387420489 z. -/
def route755 : Chain :=
  ⟨⟨6157634770, 9663676416⟩, 30, [], 30⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6157634770 9663676416 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 5345447 (mod 8388608): B = 6157955026 (mod 9663676416), clock 30, endpoint 740624330 + 1162261467 z. -/
def route756 : Chain :=
  ⟨⟨6157955026, 9663676416⟩, 30, [], 30⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6157955026 9663676416 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 5346287 (mod 8388608): B = 6158922706 (mod 9663676416), clock 30, endpoint 82304525 + 129140163 z. -/
def route757 : Chain :=
  ⟨⟨6158922706, 9663676416⟩, 30, [], 30⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6158922706 9663676416 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 5346530 (mod 8388608): B = 6159202642 (mod 9663676416), clock 30, endpoint 246924794 + 387420489 z. -/
def route758 : Chain :=
  ⟨⟨6159202642, 9663676416⟩, 30, [], 30⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6159202642 9663676416 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 5346651 (mod 8388608): B = 6159342034 (mod 9663676416), clock 30, endpoint 246930383 + 387420489 z. -/
def route759 : Chain :=
  ⟨⟨6159342034, 9663676416⟩, 30, [], 30⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6159342034 9663676416 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 5346751 (mod 8388608): B = 6159457234 (mod 9663676416), clock 30, endpoint 2222415002 + 3486784401 z. -/
def route760 : Chain :=
  ⟨⟨6159457234, 9663676416⟩, 30, [], 30⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6159457234 9663676416 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 5346846 (mod 8388608): B = 6159566674 (mod 9663676416), clock 30, endpoint 740818163 + 1162261467 z. -/
def route761 : Chain :=
  ⟨⟨6159566674, 9663676416⟩, 30, [], 30⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6159566674 9663676416 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 5346865 (mod 8388608): B = 6159588562 (mod 9663676416), clock 30, endpoint 2222462387 + 3486784401 z. -/
def route762 : Chain :=
  ⟨⟨6159588562, 9663676416⟩, 30, [], 30⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6159588562 9663676416 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 5346981 (mod 8388608): B = 6159722194 (mod 9663676416), clock 30, endpoint 82315208 + 129140163 z. -/
def route763 : Chain :=
  ⟨⟨6159722194, 9663676416⟩, 30, [], 30⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6159722194 9663676416 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 5347026 (mod 8388608): B = 6159774034 (mod 9663676416), clock 30, endpoint 740843102 + 1162261467 z. -/
def route764 : Chain :=
  ⟨⟨6159774034, 9663676416⟩, 30, [], 30⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6159774034 9663676416 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 5347746 (mod 8388608): B = 6160603474 (mod 9663676416), clock 30, endpoint 246980954 + 387420489 z. -/
def route765 : Chain :=
  ⟨⟨6160603474, 9663676416⟩, 30, [], 30⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6160603474 9663676416 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 5347867 (mod 8388608): B = 6160742866 (mod 9663676416), clock 30, endpoint 740959625 + 1162261467 z. -/
def route766 : Chain :=
  ⟨⟨6160742866, 9663676416⟩, 30, [], 30⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6160742866 9663676416 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 5348232 (mod 8388608): B = 6161163346 (mod 9663676416), clock 30, endpoint 741010196 + 1162261467 z. -/
def route767 : Chain :=
  ⟨⟨6161163346, 9663676416⟩, 30, [], 30⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6161163346 9663676416 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 5348398 (mod 8388608): B = 6161354578 (mod 9663676416), clock 30, endpoint 2223099587 + 3486784401 z. -/
def route768 : Chain :=
  ⟨⟨6161354578, 9663676416⟩, 30, [], 30⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6161354578 9663676416 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 5348536 (mod 8388608): B = 6161513554 (mod 9663676416), clock 30, endpoint 741052316 + 1162261467 z. -/
def route769 : Chain :=
  ⟨⟨6161513554, 9663676416⟩, 30, [], 30⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6161513554 9663676416 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 5348552 (mod 8388608): B = 6161531986 (mod 9663676416), clock 30, endpoint 247018178 + 387420489 z. -/
def route770 : Chain :=
  ⟨⟨6161531986, 9663676416⟩, 30, [], 30⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6161531986 9663676416 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 5348650 (mod 8388608): B = 6161644882 (mod 9663676416), clock 30, endpoint 741068111 + 1162261467 z. -/
def route771 : Chain :=
  ⟨⟨6161644882, 9663676416⟩, 30, [], 30⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6161644882 9663676416 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 5348703 (mod 8388608): B = 6161705938 (mod 9663676416), clock 30, endpoint 247025153 + 387420489 z. -/
def route772 : Chain :=
  ⟨⟨6161705938, 9663676416⟩, 30, [], 30⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6161705938 9663676416 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 5349106 (mod 8388608): B = 6162170194 (mod 9663676416), clock 30, endpoint 741131291 + 1162261467 z. -/
def route773 : Chain :=
  ⟨⟨6162170194, 9663676416⟩, 30, [], 30⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6162170194 9663676416 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 5349220 (mod 8388608): B = 6162301522 (mod 9663676416), clock 30, endpoint 741147086 + 1162261467 z. -/
def route774 : Chain :=
  ⟨⟨6162301522, 9663676416⟩, 30, [], 30⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6162301522 9663676416 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 5349236 (mod 8388608): B = 6162319954 (mod 9663676416), clock 30, endpoint 247049768 + 387420489 z. -/
def route775 : Chain :=
  ⟨⟨6162319954, 9663676416⟩, 30, [], 30⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6162319954 9663676416 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 5349491 (mod 8388608): B = 6162613714 (mod 9663676416), clock 30, endpoint 741184634 + 1162261467 z. -/
def route776 : Chain :=
  ⟨⟨6162613714, 9663676416⟩, 30, [], 30⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6162613714 9663676416 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 5349854 (mod 8388608): B = 6163031890 (mod 9663676416), clock 30, endpoint 9151049 + 14348907 z. -/
def route777 : Chain :=
  ⟨⟨6163031890, 9663676416⟩, 30, [], 30⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6163031890 9663676416 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 5350296 (mod 8388608): B = 6163541074 (mod 9663676416), clock 30, endpoint 741296168 + 1162261467 z. -/
def route778 : Chain :=
  ⟨⟨6163541074, 9663676416⟩, 30, [], 30⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6163541074 9663676416 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 5350858 (mod 8388608): B = 6164188498 (mod 9663676416), clock 30, endpoint 2224122104 + 3486784401 z. -/
def route779 : Chain :=
  ⟨⟨6164188498, 9663676416⟩, 30, [], 30⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6164188498 9663676416 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 5350964 (mod 8388608): B = 6164310610 (mod 9663676416), clock 30, endpoint 82376525 + 129140163 z. -/
def route780 : Chain :=
  ⟨⟨6164310610, 9663676416⟩, 30, [], 30⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6164310610 9663676416 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 5351284 (mod 8388608): B = 6164679250 (mod 9663676416), clock 30, endpoint 741433058 + 1162261467 z. -/
def route781 : Chain :=
  ⟨⟨6164679250, 9663676416⟩, 30, [], 30⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6164679250 9663676416 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 5351288 (mod 8388608): B = 6164683858 (mod 9663676416), clock 30, endpoint 247144538 + 387420489 z. -/
def route782 : Chain :=
  ⟨⟨6164683858, 9663676416⟩, 30, [], 30⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6164683858 9663676416 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 5351646 (mod 8388608): B = 6165096274 (mod 9663676416), clock 30, endpoint 180180420941 + 282429536481 z. -/
def route783 : Chain :=
  ⟨⟨6165096274, 9663676416⟩, 30, [], 30⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6165096274 9663676416 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 5351990 (mod 8388608): B = 6165492562 (mod 9663676416), clock 30, endpoint 82392320 + 129140163 z. -/
def route784 : Chain :=
  ⟨⟨6165492562, 9663676416⟩, 30, [], 30⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6165492562 9663676416 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 5352099 (mod 8388608): B = 6165618130 (mod 9663676416), clock 30, endpoint 247181993 + 387420489 z. -/
def route785 : Chain :=
  ⟨⟨6165618130, 9663676416⟩, 30, [], 30⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6165618130 9663676416 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 5352166 (mod 8388608): B = 6165695314 (mod 9663676416), clock 30, endpoint 741555263 + 1162261467 z. -/
def route786 : Chain :=
  ⟨⟨6165695314, 9663676416⟩, 30, [], 30⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6165695314 9663676416 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 5352691 (mod 8388608): B = 6166300114 (mod 9663676416), clock 30, endpoint 6674652011 + 10460353203 z. -/
def route787 : Chain :=
  ⟨⟨6166300114, 9663676416⟩, 30, [], 30⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6166300114 9663676416 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 5353090 (mod 8388608): B = 6166759762 (mod 9663676416), clock 30, endpoint 2225049851 + 3486784401 z. -/
def route788 : Chain :=
  ⟨⟨6166759762, 9663676416⟩, 30, [], 30⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6166759762 9663676416 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 5353432 (mod 8388608): B = 6167153746 (mod 9663676416), clock 30, endpoint 2225192006 + 3486784401 z. -/
def route789 : Chain :=
  ⟨⟨6167153746, 9663676416⟩, 30, [], 30⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6167153746 9663676416 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 5353527 (mod 8388608): B = 6167263186 (mod 9663676416), clock 30, endpoint 6675694481 + 10460353203 z. -/
def route790 : Chain :=
  ⟨⟨6167263186, 9663676416⟩, 30, [], 30⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6167263186 9663676416 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 5353533 (mod 8388608): B = 6167270098 (mod 9663676416), clock 30, endpoint 27472025 + 43046721 z. -/
def route791 : Chain :=
  ⟨⟨6167270098, 9663676416⟩, 30, [], 30⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6167270098 9663676416 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 5353655 (mod 8388608): B = 6167410642 (mod 9663676416), clock 30, endpoint 2225284697 + 3486784401 z. -/
def route792 : Chain :=
  ⟨⟨6167410642, 9663676416⟩, 30, [], 30⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6167410642 9663676416 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 5353802 (mod 8388608): B = 6167579986 (mod 9663676416), clock 30, endpoint 2225345798 + 3486784401 z. -/
def route793 : Chain :=
  ⟨⟨6167579986, 9663676416⟩, 30, [], 30⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6167579986 9663676416 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 5353928 (mod 8388608): B = 6167725138 (mod 9663676416), clock 30, endpoint 82422155 + 129140163 z. -/
def route794 : Chain :=
  ⟨⟨6167725138, 9663676416⟩, 30, [], 30⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6167725138 9663676416 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 5354054 (mod 8388608): B = 6167870290 (mod 9663676416), clock 30, endpoint 247272284 + 387420489 z. -/
def route795 : Chain :=
  ⟨⟨6167870290, 9663676416⟩, 30, [], 30⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6167870290 9663676416 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 5354264 (mod 8388608): B = 6168112210 (mod 9663676416), clock 30, endpoint 2225537831 + 3486784401 z. -/
def route796 : Chain :=
  ⟨⟨6168112210, 9663676416⟩, 30, [], 30⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6168112210 9663676416 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 5354910 (mod 8388608): B = 6168856402 (mod 9663676416), clock 30, endpoint 2225806346 + 3486784401 z. -/
def route797 : Chain :=
  ⟨⟨6168856402, 9663676416⟩, 30, [], 30⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6168856402 9663676416 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 5355237 (mod 8388608): B = 6169233106 (mod 9663676416), clock 30, endpoint 6677826806 + 10460353203 z. -/
def route798 : Chain :=
  ⟨⟨6169233106, 9663676416⟩, 30, [], 30⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6169233106 9663676416 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 5355471 (mod 8388608): B = 6169502674 (mod 9663676416), clock 30, endpoint 27481970 + 43046721 z. -/
def route799 : Chain :=
  ⟨⟨6169502674, 9663676416⟩, 30, [], 30⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6169502674 9663676416 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 5355522 (mod 8388608): B = 6169561426 (mod 9663676416), clock 30, endpoint 2226060731 + 3486784401 z. -/
def route800 : Chain :=
  ⟨⟨6169561426, 9663676416⟩, 30, [], 30⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6169561426 9663676416 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 5355828 (mod 8388608): B = 6169913938 (mod 9663676416), clock 30, endpoint 82451405 + 129140163 z. -/
def route801 : Chain :=
  ⟨⟨6169913938, 9663676416⟩, 30, [], 30⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6169913938 9663676416 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 5356009 (mod 8388608): B = 6170122450 (mod 9663676416), clock 30, endpoint 742087718 + 1162261467 z. -/
def route802 : Chain :=
  ⟨⟨6170122450, 9663676416⟩, 30, [], 30⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6170122450 9663676416 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 5356403 (mod 8388608): B = 6170576338 (mod 9663676416), clock 30, endpoint 247380770 + 387420489 z. -/
def route803 : Chain :=
  ⟨⟨6170576338, 9663676416⟩, 30, [], 30⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6170576338 9663676416 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 5356529 (mod 8388608): B = 6170721490 (mod 9663676416), clock 30, endpoint 742159766 + 1162261467 z. -/
def route804 : Chain :=
  ⟨⟨6170721490, 9663676416⟩, 30, [], 30⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6170721490 9663676416 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 5356590 (mod 8388608): B = 6170791762 (mod 9663676416), clock 30, endpoint 742168217 + 1162261467 z. -/
def route805 : Chain :=
  ⟨⟨6170791762, 9663676416⟩, 30, [], 30⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6170791762 9663676416 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 5356664 (mod 8388608): B = 6170877010 (mod 9663676416), clock 30, endpoint 82464275 + 129140163 z. -/
def route806 : Chain :=
  ⟨⟨6170877010, 9663676416⟩, 30, [], 30⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6170877010 9663676416 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 5356677 (mod 8388608): B = 6170891986 (mod 9663676416), clock 30, endpoint 247393424 + 387420489 z. -/
def route807 : Chain :=
  ⟨⟨6170891986, 9663676416⟩, 30, [], 30⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6170891986 9663676416 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 5356776 (mod 8388608): B = 6171006034 (mod 9663676416), clock 30, endpoint 2226581966 + 3486784401 z. -/
def route808 : Chain :=
  ⟨⟨6171006034, 9663676416⟩, 30, [], 30⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6171006034 9663676416 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 5356851 (mod 8388608): B = 6171092434 (mod 9663676416), clock 30, endpoint 742204379 + 1162261467 z. -/
def route809 : Chain :=
  ⟨⟨6171092434, 9663676416⟩, 30, [], 30⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6171092434 9663676416 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 5356867 (mod 8388608): B = 6171110866 (mod 9663676416), clock 30, endpoint 247402199 + 387420489 z. -/
def route810 : Chain :=
  ⟨⟨6171110866, 9663676416⟩, 30, [], 30⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6171110866 9663676416 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 5356871 (mod 8388608): B = 6171115474 (mod 9663676416), clock 30, endpoint 742207151 + 1162261467 z. -/
def route811 : Chain :=
  ⟨⟨6171115474, 9663676416⟩, 30, [], 30⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6171115474 9663676416 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 5356883 (mod 8388608): B = 6171129298 (mod 9663676416), clock 30, endpoint 742208813 + 1162261467 z. -/
def route812 : Chain :=
  ⟨⟨6171129298, 9663676416⟩, 30, [], 30⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6171129298 9663676416 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 5357011 (mod 8388608): B = 6171276754 (mod 9663676416), clock 30, endpoint 247408850 + 387420489 z. -/
def route813 : Chain :=
  ⟨⟨6171276754, 9663676416⟩, 30, [], 30⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6171276754 9663676416 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 5357079 (mod 8388608): B = 6171355090 (mod 9663676416), clock 30, endpoint 742235969 + 1162261467 z. -/
def route814 : Chain :=
  ⟨⟨6171355090, 9663676416⟩, 30, [], 30⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6171355090 9663676416 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 5357160 (mod 8388608): B = 6171448402 (mod 9663676416), clock 30, endpoint 742247192 + 1162261467 z. -/
def route815 : Chain :=
  ⟨⟨6171448402, 9663676416⟩, 30, [], 30⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6171448402 9663676416 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 5357361 (mod 8388608): B = 6171679954 (mod 9663676416), clock 30, endpoint 247425014 + 387420489 z. -/
def route816 : Chain :=
  ⟨⟨6171679954, 9663676416⟩, 30, [], 30⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6171679954 9663676416 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 5357399 (mod 8388608): B = 6171723730 (mod 9663676416), clock 30, endpoint 247426769 + 387420489 z. -/
def route817 : Chain :=
  ⟨⟨6171723730, 9663676416⟩, 30, [], 30⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6171723730 9663676416 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 5358290 (mod 8388608): B = 6172750162 (mod 9663676416), clock 30, endpoint 742403756 + 1162261467 z. -/
def route818 : Chain :=
  ⟨⟨6172750162, 9663676416⟩, 30, [], 30⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6172750162 9663676416 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 5358341 (mod 8388608): B = 6172808914 (mod 9663676416), clock 30, endpoint 247470275 + 387420489 z. -/
def route819 : Chain :=
  ⟨⟨6172808914, 9663676416⟩, 30, [], 30⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6172808914 9663676416 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 5358375 (mod 8388608): B = 6172848082 (mod 9663676416), clock 30, endpoint 2227246598 + 3486784401 z. -/
def route820 : Chain :=
  ⟨⟨6172848082, 9663676416⟩, 30, [], 30⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6172848082 9663676416 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 5358638 (mod 8388608): B = 6173151058 (mod 9663676416), clock 30, endpoint 247483991 + 387420489 z. -/
def route821 : Chain :=
  ⟨⟨6173151058, 9663676416⟩, 30, [], 30⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6173151058 9663676416 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 5358904 (mod 8388608): B = 6173457490 (mod 9663676416), clock 30, endpoint 247496276 + 387420489 z. -/
def route822 : Chain :=
  ⟨⟨6173457490, 9663676416⟩, 30, [], 30⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6173457490 9663676416 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 5359131 (mod 8388608): B = 6173718994 (mod 9663676416), clock 30, endpoint 742520279 + 1162261467 z. -/
def route823 : Chain :=
  ⟨⟨6173718994, 9663676416⟩, 30, [], 30⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6173718994 9663676416 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 5359379 (mod 8388608): B = 6174004690 (mod 9663676416), clock 30, endpoint 742554641 + 1162261467 z. -/
def route824 : Chain :=
  ⟨⟨6174004690, 9663676416⟩, 30, [], 30⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6174004690 9663676416 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 5359578 (mod 8388608): B = 6174233938 (mod 9663676416), clock 30, endpoint 6683239898 + 10460353203 z. -/
def route825 : Chain :=
  ⟨⟨6174233938, 9663676416⟩, 30, [], 30⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6174233938 9663676416 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 5360677 (mod 8388608): B = 6175499986 (mod 9663676416), clock 30, endpoint 9169562 + 14348907 z. -/
def route826 : Chain :=
  ⟨⟨6175499986, 9663676416⟩, 30, [], 30⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6175499986 9663676416 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 5360875 (mod 8388608): B = 6175728082 (mod 9663676416), clock 30, endpoint 82529102 + 129140163 z. -/
def route827 : Chain :=
  ⟨⟨6175728082, 9663676416⟩, 30, [], 30⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6175728082 9663676416 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 5360881 (mod 8388608): B = 6175734994 (mod 9663676416), clock 30, endpoint 742762745 + 1162261467 z. -/
def route828 : Chain :=
  ⟨⟨6175734994, 9663676416⟩, 30, [], 30⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6175734994 9663676416 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 5361407 (mod 8388608): B = 6176340946 (mod 9663676416), clock 30, endpoint 82537292 + 129140163 z. -/
def route829 : Chain :=
  ⟨⟨6176340946, 9663676416⟩, 30, [], 30⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6176340946 9663676416 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 5361799 (mod 8388608): B = 6176792530 (mod 9663676416), clock 30, endpoint 247629980 + 387420489 z. -/
def route830 : Chain :=
  ⟨⟨6176792530, 9663676416⟩, 30, [], 30⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6176792530 9663676416 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 5361982 (mod 8388608): B = 6177003346 (mod 9663676416), clock 30, endpoint 247638431 + 387420489 z. -/
def route831 : Chain :=
  ⟨⟨6177003346, 9663676416⟩, 30, [], 30⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6177003346 9663676416 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 5362079 (mod 8388608): B = 6177115090 (mod 9663676416), clock 30, endpoint 2228786192 + 3486784401 z. -/
def route832 : Chain :=
  ⟨⟨6177115090, 9663676416⟩, 30, [], 30⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6177115090 9663676416 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 5362083 (mod 8388608): B = 6177119698 (mod 9663676416), clock 30, endpoint 27515900 + 43046721 z. -/
def route833 : Chain :=
  ⟨⟨6177119698, 9663676416⟩, 30, [], 30⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6177119698 9663676416 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 5362096 (mod 8388608): B = 6177134674 (mod 9663676416), clock 30, endpoint 247643696 + 387420489 z. -/
def route834 : Chain :=
  ⟨⟨6177134674, 9663676416⟩, 30, [], 30⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6177134674 9663676416 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 5362307 (mod 8388608): B = 6177377746 (mod 9663676416), clock 30, endpoint 2228880962 + 3486784401 z. -/
def route835 : Chain :=
  ⟨⟨6177377746, 9663676416⟩, 30, [], 30⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6177377746 9663676416 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 5362547 (mod 8388608): B = 6177654226 (mod 9663676416), clock 30, endpoint 82554842 + 129140163 z. -/
def route836 : Chain :=
  ⟨⟨6177654226, 9663676416⟩, 30, [], 30⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6177654226 9663676416 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 5362583 (mod 8388608): B = 6177695698 (mod 9663676416), clock 30, endpoint 2228995685 + 3486784401 z. -/
def route837 : Chain :=
  ⟨⟨6177695698, 9663676416⟩, 30, [], 30⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6177695698 9663676416 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 5363155 (mod 8388608): B = 6178354642 (mod 9663676416), clock 30, endpoint 82564202 + 129140163 z. -/
def route838 : Chain :=
  ⟨⟨6178354642, 9663676416⟩, 30, [], 30⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6178354642 9663676416 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 5363267 (mod 8388608): B = 6178483666 (mod 9663676416), clock 30, endpoint 2229279995 + 3486784401 z. -/
def route839 : Chain :=
  ⟨⟨6178483666, 9663676416⟩, 30, [], 30⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6178483666 9663676416 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 5363410 (mod 8388608): B = 6178648402 (mod 9663676416), clock 30, endpoint 2229339431 + 3486784401 z. -/
def route840 : Chain :=
  ⟨⟨6178648402, 9663676416⟩, 30, [], 30⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6178648402 9663676416 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 5363586 (mod 8388608): B = 6178851154 (mod 9663676416), clock 30, endpoint 247712510 + 387420489 z. -/
def route841 : Chain :=
  ⟨⟨6178851154, 9663676416⟩, 30, [], 30⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6178851154 9663676416 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 5363704 (mod 8388608): B = 6178987090 (mod 9663676416), clock 30, endpoint 743153879 + 1162261467 z. -/
def route842 : Chain :=
  ⟨⟨6178987090, 9663676416⟩, 30, [], 30⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6178987090 9663676416 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 5363839 (mod 8388608): B = 6179142610 (mod 9663676416), clock 30, endpoint 82574732 + 129140163 z. -/
def route843 : Chain :=
  ⟨⟨6179142610, 9663676416⟩, 30, [], 30⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6179142610 9663676416 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 5363922 (mod 8388608): B = 6179238226 (mod 9663676416), clock 30, endpoint 743184083 + 1162261467 z. -/
def route844 : Chain :=
  ⟨⟨6179238226, 9663676416⟩, 30, [], 30⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6179238226 9663676416 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 5363982 (mod 8388608): B = 6179307346 (mod 9663676416), clock 30, endpoint 743192396 + 1162261467 z. -/
def route845 : Chain :=
  ⟨⟨6179307346, 9663676416⟩, 30, [], 30⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6179307346 9663676416 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 5364034 (mod 8388608): B = 6179367250 (mod 9663676416), clock 30, endpoint 247733201 + 387420489 z. -/
def route846 : Chain :=
  ⟨⟨6179367250, 9663676416⟩, 30, [], 30⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6179367250 9663676416 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 5364046 (mod 8388608): B = 6179381074 (mod 9663676416), clock 30, endpoint 743201264 + 1162261467 z. -/
def route847 : Chain :=
  ⟨⟨6179381074, 9663676416⟩, 30, [], 30⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6179381074 9663676416 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 5364148 (mod 8388608): B = 6179498578 (mod 9663676416), clock 30, endpoint 247738466 + 387420489 z. -/
def route848 : Chain :=
  ⟨⟨6179498578, 9663676416⟩, 30, [], 30⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6179498578 9663676416 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 5364306 (mod 8388608): B = 6179680594 (mod 9663676416), clock 30, endpoint 2229711860 + 3486784401 z. -/
def route849 : Chain :=
  ⟨⟨6179680594, 9663676416⟩, 30, [], 30⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6179680594 9663676416 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 5364379 (mod 8388608): B = 6179764690 (mod 9663676416), clock 30, endpoint 82583045 + 129140163 z. -/
def route850 : Chain :=
  ⟨⟨6179764690, 9663676416⟩, 30, [], 30⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6179764690 9663676416 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 5364384 (mod 8388608): B = 6179770450 (mod 9663676416), clock 30, endpoint 247749365 + 387420489 z. -/
def route851 : Chain :=
  ⟨⟨6179770450, 9663676416⟩, 30, [], 30⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6179770450 9663676416 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 5364482 (mod 8388608): B = 6179883346 (mod 9663676416), clock 30, endpoint 743261672 + 1162261467 z. -/
def route852 : Chain :=
  ⟨⟨6179883346, 9663676416⟩, 30, [], 30⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6179883346 9663676416 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 5364521 (mod 8388608): B = 6179928274 (mod 9663676416), clock 30, endpoint 2229801230 + 3486784401 z. -/
def route853 : Chain :=
  ⟨⟨6179928274, 9663676416⟩, 30, [], 30⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6179928274 9663676416 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 5364637 (mod 8388608): B = 6180061906 (mod 9663676416), clock 30, endpoint 82587017 + 129140163 z. -/
def route854 : Chain :=
  ⟨⟨6180061906, 9663676416⟩, 30, [], 30⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6180061906 9663676416 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 5365062 (mod 8388608): B = 6180551506 (mod 9663676416), clock 30, endpoint 82593560 + 129140163 z. -/
def route855 : Chain :=
  ⟨⟨6180551506, 9663676416⟩, 30, [], 30⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6180551506 9663676416 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 5365093 (mod 8388608): B = 6180587218 (mod 9663676416), clock 30, endpoint 82594037 + 129140163 z. -/
def route856 : Chain :=
  ⟨⟨6180587218, 9663676416⟩, 30, [], 30⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6180587218 9663676416 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 5365518 (mod 8388608): B = 6181076818 (mod 9663676416), clock 30, endpoint 82600580 + 129140163 z. -/
def route857 : Chain :=
  ⟨⟨6181076818, 9663676416⟩, 30, [], 30⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6181076818 9663676416 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 5365744 (mod 8388608): B = 6181337170 (mod 9663676416), clock 30, endpoint 247812176 + 387420489 z. -/
def route858 : Chain :=
  ⟨⟨6181337170, 9663676416⟩, 30, [], 30⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6181337170 9663676416 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 5366086 (mod 8388608): B = 6181731154 (mod 9663676416), clock 30, endpoint 247827971 + 387420489 z. -/
def route859 : Chain :=
  ⟨⟨6181731154, 9663676416⟩, 30, [], 30⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6181731154 9663676416 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 5366231 (mod 8388608): B = 6181898194 (mod 9663676416), clock 30, endpoint 2230512005 + 3486784401 z. -/
def route860 : Chain :=
  ⟨⟨6181898194, 9663676416⟩, 30, [], 30⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6181898194 9663676416 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 5366311 (mod 8388608): B = 6181990354 (mod 9663676416), clock 30, endpoint 743515085 + 1162261467 z. -/
def route861 : Chain :=
  ⟨⟨6181990354, 9663676416⟩, 30, [], 30⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6181990354 9663676416 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 5366398 (mod 8388608): B = 6182090578 (mod 9663676416), clock 30, endpoint 247842380 + 387420489 z. -/
def route862 : Chain :=
  ⟨⟨6182090578, 9663676416⟩, 30, [], 30⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6182090578 9663676416 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 5366615 (mod 8388608): B = 6182340562 (mod 9663676416), clock 30, endpoint 743557205 + 1162261467 z. -/
def route863 : Chain :=
  ⟨⟨6182340562, 9663676416⟩, 30, [], 30⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6182340562 9663676416 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 5366740 (mod 8388608): B = 6182484562 (mod 9663676416), clock 30, endpoint 247858175 + 387420489 z. -/
def route864 : Chain :=
  ⟨⟨6182484562, 9663676416⟩, 30, [], 30⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6182484562 9663676416 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 5366854 (mod 8388608): B = 6182615890 (mod 9663676416), clock 30, endpoint 247863440 + 387420489 z. -/
def route865 : Chain :=
  ⟨⟨6182615890, 9663676416⟩, 30, [], 30⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6182615890 9663676416 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 5367768 (mod 8388608): B = 6183668818 (mod 9663676416), clock 30, endpoint 743716955 + 1162261467 z. -/
def route866 : Chain :=
  ⟨⟨6183668818, 9663676416⟩, 30, [], 30⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6183668818 9663676416 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 5367891 (mod 8388608): B = 6183810514 (mod 9663676416), clock 30, endpoint 743734001 + 1162261467 z. -/
def route867 : Chain :=
  ⟨⟨6183810514, 9663676416⟩, 30, [], 30⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6183810514 9663676416 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 5368072 (mod 8388608): B = 6184019026 (mod 9663676416), clock 30, endpoint 743759075 + 1162261467 z. -/
def route868 : Chain :=
  ⟨⟨6184019026, 9663676416⟩, 30, [], 30⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6184019026 9663676416 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 5368359 (mod 8388608): B = 6184349650 (mod 9663676416), clock 30, endpoint 247932947 + 387420489 z. -/
def route869 : Chain :=
  ⟨⟨6184349650, 9663676416⟩, 30, [], 30⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6184349650 9663676416 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 5368436 (mod 8388608): B = 6184438354 (mod 9663676416), clock 30, endpoint 743809508 + 1162261467 z. -/
def route870 : Chain :=
  ⟨⟨6184438354, 9663676416⟩, 30, [], 30⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6184438354 9663676416 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 5368814 (mod 8388608): B = 6184873810 (mod 9663676416), clock 30, endpoint 2231585642 + 3486784401 z. -/
def route871 : Chain :=
  ⟨⟨6184873810, 9663676416⟩, 30, [], 30⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6184873810 9663676416 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 5368838 (mod 8388608): B = 6184901458 (mod 9663676416), clock 30, endpoint 82651691 + 129140163 z. -/
def route872 : Chain :=
  ⟨⟨6184901458, 9663676416⟩, 30, [], 30⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6184901458 9663676416 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 5368870 (mod 8388608): B = 6184938322 (mod 9663676416), clock 30, endpoint 743869640 + 1162261467 z. -/
def route873 : Chain :=
  ⟨⟨6184938322, 9663676416⟩, 30, [], 30⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6184938322 9663676416 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 5369202 (mod 8388608): B = 6185320786 (mod 9663676416), clock 30, endpoint 247971881 + 387420489 z. -/
def route874 : Chain :=
  ⟨⟨6185320786, 9663676416⟩, 30, [], 30⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6185320786 9663676416 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 5369451 (mod 8388608): B = 6185607634 (mod 9663676416), clock 30, endpoint 247983383 + 387420489 z. -/
def route875 : Chain :=
  ⟨⟨6185607634, 9663676416⟩, 30, [], 30⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6185607634 9663676416 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 5369707 (mod 8388608): B = 6185902546 (mod 9663676416), clock 30, endpoint 27555023 + 43046721 z. -/
def route876 : Chain :=
  ⟨⟨6185902546, 9663676416⟩, 30, [], 30⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6185902546 9663676416 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 5369950 (mod 8388608): B = 6186182482 (mod 9663676416), clock 30, endpoint 82668809 + 129140163 z. -/
def route877 : Chain :=
  ⟨⟨6186182482, 9663676416⟩, 30, [], 30⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6186182482 9663676416 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 5370100 (mod 8388608): B = 6186355282 (mod 9663676416), clock 30, endpoint 2232120179 + 3486784401 z. -/
def route878 : Chain :=
  ⟨⟨6186355282, 9663676416⟩, 30, [], 30⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6186355282 9663676416 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 5370514 (mod 8388608): B = 6186832210 (mod 9663676416), clock 30, endpoint 2232292259 + 3486784401 z. -/
def route879 : Chain :=
  ⟨⟨6186832210, 9663676416⟩, 30, [], 30⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6186832210 9663676416 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 5370791 (mod 8388608): B = 6187151314 (mod 9663676416), clock 30, endpoint 248045267 + 387420489 z. -/
def route880 : Chain :=
  ⟨⟨6187151314, 9663676416⟩, 30, [], 30⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6187151314 9663676416 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 5371128 (mod 8388608): B = 6187539538 (mod 9663676416), clock 30, endpoint 82686944 + 129140163 z. -/
def route881 : Chain :=
  ⟨⟨6187539538, 9663676416⟩, 30, [], 30⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6187539538 9663676416 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 5371377 (mod 8388608): B = 6187826386 (mod 9663676416), clock 30, endpoint 2232650972 + 3486784401 z. -/
def route882 : Chain :=
  ⟨⟨6187826386, 9663676416⟩, 30, [], 30⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6187826386 9663676416 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 5371551 (mod 8388608): B = 6188026834 (mod 9663676416), clock 30, endpoint 248080367 + 387420489 z. -/
def route883 : Chain :=
  ⟨⟨6188026834, 9663676416⟩, 30, [], 30⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6188026834 9663676416 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 5371653 (mod 8388608): B = 6188144338 (mod 9663676416), clock 30, endpoint 744255236 + 1162261467 z. -/
def route884 : Chain :=
  ⟨⟨6188144338, 9663676416⟩, 30, [], 30⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6188144338 9663676416 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 5371743 (mod 8388608): B = 6188248018 (mod 9663676416), clock 30, endpoint 744267701 + 1162261467 z. -/
def route885 : Chain :=
  ⟨⟨6188248018, 9663676416⟩, 30, [], 30⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6188248018 9663676416 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 5371825 (mod 8388608): B = 6188342482 (mod 9663676416), clock 30, endpoint 248093021 + 387420489 z. -/
def route886 : Chain :=
  ⟨⟨6188342482, 9663676416⟩, 30, [], 30⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6188342482 9663676416 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 5372019 (mod 8388608): B = 6188565970 (mod 9663676416), clock 30, endpoint 744305942 + 1162261467 z. -/
def route887 : Chain :=
  ⟨⟨6188565970, 9663676416⟩, 30, [], 30⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6188565970 9663676416 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 5372216 (mod 8388608): B = 6188792914 (mod 9663676416), clock 30, endpoint 744333239 + 1162261467 z. -/
def route888 : Chain :=
  ⟨⟨6188792914, 9663676416⟩, 30, [], 30⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6188792914 9663676416 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 5372280 (mod 8388608): B = 6188866642 (mod 9663676416), clock 30, endpoint 248114036 + 387420489 z. -/
def route889 : Chain :=
  ⟨⟨6188866642, 9663676416⟩, 30, [], 30⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6188866642 9663676416 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 5372707 (mod 8388608): B = 6189358546 (mod 9663676416), clock 30, endpoint 2233203797 + 3486784401 z. -/
def route890 : Chain :=
  ⟨⟨6189358546, 9663676416⟩, 30, [], 30⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6189358546 9663676416 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 5373273 (mod 8388608): B = 6190010578 (mod 9663676416), clock 30, endpoint 744479687 + 1162261467 z. -/
def route891 : Chain :=
  ⟨⟨6190010578, 9663676416⟩, 30, [], 30⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6190010578 9663676416 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 5373383 (mod 8388608): B = 6190137298 (mod 9663676416), clock 30, endpoint 248164976 + 387420489 z. -/
def route892 : Chain :=
  ⟨⟨6190137298, 9663676416⟩, 30, [], 30⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6190137298 9663676416 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 5373573 (mod 8388608): B = 6190356178 (mod 9663676416), clock 30, endpoint 248173751 + 387420489 z. -/
def route893 : Chain :=
  ⟨⟨6190356178, 9663676416⟩, 30, [], 30⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6190356178 9663676416 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 5373611 (mod 8388608): B = 6190399954 (mod 9663676416), clock 30, endpoint 248175506 + 387420489 z. -/
def route894 : Chain :=
  ⟨⟨6190399954, 9663676416⟩, 30, [], 30⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6190399954 9663676416 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 5374367 (mod 8388608): B = 6191270866 (mod 9663676416), clock 30, endpoint 744631262 + 1162261467 z. -/
def route895 : Chain :=
  ⟨⟨6191270866, 9663676416⟩, 30, [], 30⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6191270866 9663676416 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 5374599 (mod 8388608): B = 6191538130 (mod 9663676416), clock 30, endpoint 248221136 + 387420489 z. -/
def route896 : Chain :=
  ⟨⟨6191538130, 9663676416⟩, 30, [], 30⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6191538130 9663676416 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 5374616 (mod 8388608): B = 6191557714 (mod 9663676416), clock 30, endpoint 744665762 + 1162261467 z. -/
def route897 : Chain :=
  ⟨⟨6191557714, 9663676416⟩, 30, [], 30⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6191557714 9663676416 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 5374769 (mod 8388608): B = 6191733970 (mod 9663676416), clock 30, endpoint 82742996 + 129140163 z. -/
def route898 : Chain :=
  ⟨⟨6191733970, 9663676416⟩, 30, [], 30⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6191733970 9663676416 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 5375207 (mod 8388608): B = 6192238546 (mod 9663676416), clock 30, endpoint 248249216 + 387420489 z. -/
def route899 : Chain :=
  ⟨⟨6192238546, 9663676416⟩, 30, [], 30⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6192238546 9663676416 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 5375698 (mod 8388608): B = 6192804178 (mod 9663676416), clock 30, endpoint 6703341077 + 10460353203 z. -/
def route900 : Chain :=
  ⟨⟨6192804178, 9663676416⟩, 30, [], 30⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6192804178 9663676416 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 5376071 (mod 8388608): B = 6193233874 (mod 9663676416), clock 30, endpoint 248289119 + 387420489 z. -/
def route901 : Chain :=
  ⟨⟨6193233874, 9663676416⟩, 30, [], 30⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6193233874 9663676416 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 5376313 (mod 8388608): B = 6193512658 (mod 9663676416), clock 30, endpoint 744900887 + 1162261467 z. -/
def route902 : Chain :=
  ⟨⟨6193512658, 9663676416⟩, 30, [], 30⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6193512658 9663676416 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 5376446 (mod 8388608): B = 6193665874 (mod 9663676416), clock 30, endpoint 248306438 + 387420489 z. -/
def route903 : Chain :=
  ⟨⟨6193665874, 9663676416⟩, 30, [], 30⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6193665874 9663676416 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 5377157 (mod 8388608): B = 6194484946 (mod 9663676416), clock 30, endpoint 745017824 + 1162261467 z. -/
def route904 : Chain :=
  ⟨⟨6194484946, 9663676416⟩, 30, [], 30⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6194484946 9663676416 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 5377641 (mod 8388608): B = 6195042514 (mod 9663676416), clock 30, endpoint 745084883 + 1162261467 z. -/
def route905 : Chain :=
  ⟨⟨6195042514, 9663676416⟩, 30, [], 30⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6195042514 9663676416 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 5378189 (mod 8388608): B = 6195673810 (mod 9663676416), clock 30, endpoint 82795646 + 129140163 z. -/
def route906 : Chain :=
  ⟨⟨6195673810, 9663676416⟩, 30, [], 30⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6195673810 9663676416 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 5378367 (mod 8388608): B = 6195878866 (mod 9663676416), clock 30, endpoint 2235556415 + 3486784401 z. -/
def route907 : Chain :=
  ⟨⟨6195878866, 9663676416⟩, 30, [], 30⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6195878866 9663676416 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 5378384 (mod 8388608): B = 6195898450 (mod 9663676416), clock 30, endpoint 248395943 + 387420489 z. -/
def route908 : Chain :=
  ⟨⟨6195898450, 9663676416⟩, 30, [], 30⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6195898450 9663676416 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 5379283 (mod 8388608): B = 6196934098 (mod 9663676416), clock 30, endpoint 27604163 + 43046721 z. -/
def route909 : Chain :=
  ⟨⟨6196934098, 9663676416⟩, 30, [], 30⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6196934098 9663676416 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 5379557 (mod 8388608): B = 6197249746 (mod 9663676416), clock 30, endpoint 82816706 + 129140163 z. -/
def route910 : Chain :=
  ⟨⟨6197249746, 9663676416⟩, 30, [], 30⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6197249746 9663676416 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 5379798 (mod 8388608): B = 6197527378 (mod 9663676416), clock 30, endpoint 248461247 + 387420489 z. -/
def route911 : Chain :=
  ⟨⟨6197527378, 9663676416⟩, 30, [], 30⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6197527378 9663676416 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 5380138 (mod 8388608): B = 6197919058 (mod 9663676416), clock 30, endpoint 2236292543 + 3486784401 z. -/
def route912 : Chain :=
  ⟨⟨6197919058, 9663676416⟩, 30, [], 30⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6197919058 9663676416 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 5380290 (mod 8388608): B = 6198094162 (mod 9663676416), clock 30, endpoint 2236355723 + 3486784401 z. -/
def route913 : Chain :=
  ⟨⟨6198094162, 9663676416⟩, 30, [], 30⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6198094162 9663676416 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 5380334 (mod 8388608): B = 6198144850 (mod 9663676416), clock 30, endpoint 745458005 + 1162261467 z. -/
def route914 : Chain :=
  ⟨⟨6198144850, 9663676416⟩, 30, [], 30⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6198144850 9663676416 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 5380550 (mod 8388608): B = 6198393682 (mod 9663676416), clock 30, endpoint 248495978 + 387420489 z. -/
def route915 : Chain :=
  ⟨⟨6198393682, 9663676416⟩, 30, [], 30⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6198393682 9663676416 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 5380638 (mod 8388608): B = 6198495058 (mod 9663676416), clock 30, endpoint 745500125 + 1162261467 z. -/
def route916 : Chain :=
  ⟨⟨6198495058, 9663676416⟩, 30, [], 30⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6198495058 9663676416 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 5380697 (mod 8388608): B = 6198563026 (mod 9663676416), clock 30, endpoint 82834256 + 129140163 z. -/
def route917 : Chain :=
  ⟨⟨6198563026, 9663676416⟩, 30, [], 30⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6198563026 9663676416 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 5380709 (mod 8388608): B = 6198576850 (mod 9663676416), clock 30, endpoint 248503322 + 387420489 z. -/
def route918 : Chain :=
  ⟨⟨6198576850, 9663676416⟩, 30, [], 30⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6198576850 9663676416 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 5380775 (mod 8388608): B = 6198652882 (mod 9663676416), clock 30, endpoint 745519106 + 1162261467 z. -/
def route919 : Chain :=
  ⟨⟨6198652882, 9663676416⟩, 30, [], 30⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6198652882 9663676416 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 5381079 (mod 8388608): B = 6199003090 (mod 9663676416), clock 30, endpoint 745561226 + 1162261467 z. -/
def route920 : Chain :=
  ⟨⟨6199003090, 9663676416⟩, 30, [], 30⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6199003090 9663676416 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 5381246 (mod 8388608): B = 6199195474 (mod 9663676416), clock 30, endpoint 745584365 + 1162261467 z. -/
def route921 : Chain :=
  ⟨⟨6199195474, 9663676416⟩, 30, [], 30⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6199195474 9663676416 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 5381383 (mod 8388608): B = 6199353298 (mod 9663676416), clock 30, endpoint 745603346 + 1162261467 z. -/
def route922 : Chain :=
  ⟨⟨6199353298, 9663676416⟩, 30, [], 30⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6199353298 9663676416 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 5381535 (mod 8388608): B = 6199528402 (mod 9663676416), clock 30, endpoint 745624406 + 1162261467 z. -/
def route923 : Chain :=
  ⟨⟨6199528402, 9663676416⟩, 30, [], 30⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6199528402 9663676416 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 5381710 (mod 8388608): B = 6199730002 (mod 9663676416), clock 30, endpoint 745648652 + 1162261467 z. -/
def route924 : Chain :=
  ⟨⟨6199730002, 9663676416⟩, 30, [], 30⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6199730002 9663676416 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 5382262 (mod 8388608): B = 6200365906 (mod 9663676416), clock 30, endpoint 82858349 + 129140163 z. -/
def route925 : Chain :=
  ⟨⟨6200365906, 9663676416⟩, 30, [], 30⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6200365906 9663676416 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 5382551 (mod 8388608): B = 6200698834 (mod 9663676416), clock 30, endpoint 745765175 + 1162261467 z. -/
def route926 : Chain :=
  ⟨⟨6200698834, 9663676416⟩, 30, [], 30⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6200698834 9663676416 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 5382750 (mod 8388608): B = 6200928082 (mod 9663676416), clock 30, endpoint 2237378240 + 3486784401 z. -/
def route927 : Chain :=
  ⟨⟨6200928082, 9663676416⟩, 30, [], 30⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6200928082 9663676416 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 5384322 (mod 8388608): B = 6202739026 (mod 9663676416), clock 30, endpoint 746010551 + 1162261467 z. -/
def route928 : Chain :=
  ⟨⟨6202739026, 9663676416⟩, 30, [], 30⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6202739026 9663676416 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 5384754 (mod 8388608): B = 6203236690 (mod 9663676416), clock 30, endpoint 2238211217 + 3486784401 z. -/
def route929 : Chain :=
  ⟨⟨6203236690, 9663676416⟩, 30, [], 30⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6203236690 9663676416 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 5384998 (mod 8388608): B = 6203517778 (mod 9663676416), clock 30, endpoint 82900469 + 129140163 z. -/
def route930 : Chain :=
  ⟨⟨6203517778, 9663676416⟩, 30, [], 30⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6203517778 9663676416 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 5385134 (mod 8388608): B = 6203674450 (mod 9663676416), clock 30, endpoint 2238369167 + 3486784401 z. -/
def route931 : Chain :=
  ⟨⟨6203674450, 9663676416⟩, 30, [], 30⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6203674450 9663676416 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 5385466 (mod 8388608): B = 6204056914 (mod 9663676416), clock 30, endpoint 2238507164 + 3486784401 z. -/
def route932 : Chain :=
  ⟨⟨6204056914, 9663676416⟩, 30, [], 30⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6204056914 9663676416 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 5385592 (mod 8388608): B = 6204202066 (mod 9663676416), clock 30, endpoint 82909613 + 129140163 z. -/
def route933 : Chain :=
  ⟨⟨6204202066, 9663676416⟩, 30, [], 30⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6204202066 9663676416 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 5387269 (mod 8388608): B = 6206133970 (mod 9663676416), clock 30, endpoint 248806289 + 387420489 z. -/
def route934 : Chain :=
  ⟨⟨6206133970, 9663676416⟩, 30, [], 30⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6206133970 9663676416 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 5387623 (mod 8388608): B = 6206541778 (mod 9663676416), clock 30, endpoint 746467913 + 1162261467 z. -/
def route935 : Chain :=
  ⟨⟨6206541778, 9663676416⟩, 30, [], 30⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6206541778 9663676416 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 5387870 (mod 8388608): B = 6206826322 (mod 9663676416), clock 30, endpoint 2239506407 + 3486784401 z. -/
def route936 : Chain :=
  ⟨⟨6206826322, 9663676416⟩, 30, [], 30⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6206826322 9663676416 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 5387879 (mod 8388608): B = 6206836690 (mod 9663676416), clock 30, endpoint 746503382 + 1162261467 z. -/
def route937 : Chain :=
  ⟨⟨6206836690, 9663676416⟩, 30, [], 30⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6206836690 9663676416 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 5387999 (mod 8388608): B = 6206974930 (mod 9663676416), clock 30, endpoint 248840003 + 387420489 z. -/
def route938 : Chain :=
  ⟨⟨6206974930, 9663676416⟩, 30, [], 30⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6206974930 9663676416 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 5388062 (mod 8388608): B = 6207047506 (mod 9663676416), clock 30, endpoint 2239586210 + 3486784401 z. -/
def route939 : Chain :=
  ⟨⟨6207047506, 9663676416⟩, 30, [], 30⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6207047506 9663676416 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 5388100 (mod 8388608): B = 6207091282 (mod 9663676416), clock 30, endpoint 82948223 + 129140163 z. -/
def route940 : Chain :=
  ⟨⟨6207091282, 9663676416⟩, 30, [], 30⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6207091282 9663676416 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 5388824 (mod 8388608): B = 6207925330 (mod 9663676416), clock 30, endpoint 746634314 + 1162261467 z. -/
def route941 : Chain :=
  ⟨⟨6207925330, 9663676416⟩, 30, [], 30⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6207925330 9663676416 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 5388911 (mod 8388608): B = 6208025554 (mod 9663676416), clock 30, endpoint 248882123 + 387420489 z. -/
def route942 : Chain :=
  ⟨⟨6208025554, 9663676416⟩, 30, [], 30⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6208025554 9663676416 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 5389029 (mod 8388608): B = 6208161490 (mod 9663676416), clock 30, endpoint 746662718 + 1162261467 z. -/
def route943 : Chain :=
  ⟨⟨6208161490, 9663676416⟩, 30, [], 30⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6208161490 9663676416 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 5389063 (mod 8388608): B = 6208200658 (mod 9663676416), clock 30, endpoint 248889143 + 387420489 z. -/
def route944 : Chain :=
  ⟨⟨6208200658, 9663676416⟩, 30, [], 30⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6208200658 9663676416 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 5389126 (mod 8388608): B = 6208273234 (mod 9663676416), clock 30, endpoint 82964018 + 129140163 z. -/
def route945 : Chain :=
  ⟨⟨6208273234, 9663676416⟩, 30, [], 30⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6208273234 9663676416 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 5389166 (mod 8388608): B = 6208319314 (mod 9663676416), clock 30, endpoint 746681699 + 1162261467 z. -/
def route946 : Chain :=
  ⟨⟨6208319314, 9663676416⟩, 30, [], 30⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6208319314 9663676416 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 5389359 (mod 8388608): B = 6208541650 (mod 9663676416), clock 30, endpoint 248902814 + 387420489 z. -/
def route947 : Chain :=
  ⟨⟨6208541650, 9663676416⟩, 30, [], 30⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6208541650 9663676416 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 5389622 (mod 8388608): B = 6208844626 (mod 9663676416), clock 30, endpoint 746744879 + 1162261467 z. -/
def route948 : Chain :=
  ⟨⟨6208844626, 9663676416⟩, 30, [], 30⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6208844626 9663676416 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 5389663 (mod 8388608): B = 6208891858 (mod 9663676416), clock 30, endpoint 248916854 + 387420489 z. -/
def route949 : Chain :=
  ⟨⟨6208891858, 9663676416⟩, 30, [], 30⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6208891858 9663676416 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 5389671 (mod 8388608): B = 6208901074 (mod 9663676416), clock 30, endpoint 248917223 + 387420489 z. -/
def route950 : Chain :=
  ⟨⟨6208901074, 9663676416⟩, 30, [], 30⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6208901074 9663676416 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 5389747 (mod 8388608): B = 6208988626 (mod 9663676416), clock 30, endpoint 248920733 + 387420489 z. -/
def route951 : Chain :=
  ⟨⟨6208988626, 9663676416⟩, 30, [], 30⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6208988626 9663676416 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 5389778 (mod 8388608): B = 6209024338 (mod 9663676416), clock 30, endpoint 2240299478 + 3486784401 z. -/
def route952 : Chain :=
  ⟨⟨6209024338, 9663676416⟩, 30, [], 30⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6209024338 9663676416 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 5389854 (mod 8388608): B = 6209111890 (mod 9663676416), clock 30, endpoint 2240331068 + 3486784401 z. -/
def route953 : Chain :=
  ⟨⟨6209111890, 9663676416⟩, 30, [], 30⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6209111890 9663676416 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 5389947 (mod 8388608): B = 6209219026 (mod 9663676416), clock 30, endpoint 9219629 + 14348907 z. -/
def route954 : Chain :=
  ⟨⟨6209219026, 9663676416⟩, 30, [], 30⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6209219026 9663676416 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 5390036 (mod 8388608): B = 6209321554 (mod 9663676416), clock 30, endpoint 248934080 + 387420489 z. -/
def route955 : Chain :=
  ⟨⟨6209321554, 9663676416⟩, 30, [], 30⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6209321554 9663676416 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 5390078 (mod 8388608): B = 6209369938 (mod 9663676416), clock 30, endpoint 746808059 + 1162261467 z. -/
def route956 : Chain :=
  ⟨⟨6209369938, 9663676416⟩, 30, [], 30⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6209369938 9663676416 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 5390469 (mod 8388608): B = 6209820370 (mod 9663676416), clock 30, endpoint 248954078 + 387420489 z. -/
def route957 : Chain :=
  ⟨⟨6209820370, 9663676416⟩, 30, [], 30⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6209820370 9663676416 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 5390568 (mod 8388608): B = 6209934418 (mod 9663676416), clock 30, endpoint 248958650 + 387420489 z. -/
def route958 : Chain :=
  ⟨⟨6209934418, 9663676416⟩, 30, [], 30⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6209934418 9663676416 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 5390686 (mod 8388608): B = 6210070354 (mod 9663676416), clock 30, endpoint 746892299 + 1162261467 z. -/
def route959 : Chain :=
  ⟨⟨6210070354, 9663676416⟩, 30, [], 30⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6210070354 9663676416 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 5390691 (mod 8388608): B = 6210076114 (mod 9663676416), clock 30, endpoint 82988111 + 129140163 z. -/
def route960 : Chain :=
  ⟨⟨6210076114, 9663676416⟩, 30, [], 30⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6210076114 9663676416 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 5390951 (mod 8388608): B = 6210375634 (mod 9663676416), clock 30, endpoint 2240787044 + 3486784401 z. -/
def route961 : Chain :=
  ⟨⟨6210375634, 9663676416⟩, 30, [], 30⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6210375634 9663676416 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 5391513 (mod 8388608): B = 6211023058 (mod 9663676416), clock 30, endpoint 83000765 + 129140163 z. -/
def route962 : Chain :=
  ⟨⟨6211023058, 9663676416⟩, 30, [], 30⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6211023058 9663676416 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 5391822 (mod 8388608): B = 6211379026 (mod 9663676416), clock 30, endpoint 249016565 + 387420489 z. -/
def route963 : Chain :=
  ⟨⟨6211379026, 9663676416⟩, 30, [], 30⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6211379026 9663676416 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 5392024 (mod 8388608): B = 6211611730 (mod 9663676416), clock 30, endpoint 6723699131 + 10460353203 z. -/
def route964 : Chain :=
  ⟨⟨6211611730, 9663676416⟩, 30, [], 30⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6211611730 9663676416 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 5392083 (mod 8388608): B = 6211679698 (mod 9663676416), clock 30, endpoint 83009540 + 129140163 z. -/
def route965 : Chain :=
  ⟨⟨6211679698, 9663676416⟩, 30, [], 30⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6211679698 9663676416 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 5392913 (mod 8388608): B = 6212635858 (mod 9663676416), clock 30, endpoint 747200855 + 1162261467 z. -/
def route966 : Chain :=
  ⟨⟨6212635858, 9663676416⟩, 30, [], 30⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6212635858 9663676416 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 5392943 (mod 8388608): B = 6212670418 (mod 9663676416), clock 30, endpoint 747205013 + 1162261467 z. -/
def route967 : Chain :=
  ⟨⟨6212670418, 9663676416⟩, 30, [], 30⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6212670418 9663676416 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 5393007 (mod 8388608): B = 6212744146 (mod 9663676416), clock 30, endpoint 249071294 + 387420489 z. -/
def route968 : Chain :=
  ⟨⟨6212744146, 9663676416⟩, 30, [], 30⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6212744146 9663676416 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 5393639 (mod 8388608): B = 6213472210 (mod 9663676416), clock 30, endpoint 2241904331 + 3486784401 z. -/
def route969 : Chain :=
  ⟨⟨6213472210, 9663676416⟩, 30, [], 30⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6213472210 9663676416 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 5394696 (mod 8388608): B = 6214689874 (mod 9663676416), clock 30, endpoint 747447893 + 1162261467 z. -/
def route970 : Chain :=
  ⟨⟨6214689874, 9663676416⟩, 30, [], 30⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6214689874 9663676416 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 5394771 (mod 8388608): B = 6214776274 (mod 9663676416), clock 30, endpoint 249152762 + 387420489 z. -/
def route971 : Chain :=
  ⟨⟨6214776274, 9663676416⟩, 30, [], 30⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6214776274 9663676416 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 5395173 (mod 8388608): B = 6215239378 (mod 9663676416), clock 30, endpoint 249171329 + 387420489 z. -/
def route972 : Chain :=
  ⟨⟨6215239378, 9663676416⟩, 30, [], 30⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6215239378 9663676416 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 5395672 (mod 8388608): B = 6215814226 (mod 9663676416), clock 30, endpoint 747583121 + 1162261467 z. -/
def route973 : Chain :=
  ⟨⟨6215814226, 9663676416⟩, 30, [], 30⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6215814226 9663676416 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 5395731 (mod 8388608): B = 6215882194 (mod 9663676416), clock 30, endpoint 83065700 + 129140163 z. -/
def route974 : Chain :=
  ⟨⟨6215882194, 9663676416⟩, 30, [], 30⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6215882194 9663676416 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 5395786 (mod 8388608): B = 6215945554 (mod 9663676416), clock 30, endpoint 747598916 + 1162261467 z. -/
def route975 : Chain :=
  ⟨⟨6215945554, 9663676416⟩, 30, [], 30⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6215945554 9663676416 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 5395845 (mod 8388608): B = 6216013522 (mod 9663676416), clock 30, endpoint 83067455 + 129140163 z. -/
def route976 : Chain :=
  ⟨⟨6216013522, 9663676416⟩, 30, [], 30⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6216013522 9663676416 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 5396078 (mod 8388608): B = 6216281938 (mod 9663676416), clock 30, endpoint 249213125 + 387420489 z. -/
def route977 : Chain :=
  ⟨⟨6216281938, 9663676416⟩, 30, [], 30⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6216281938 9663676416 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 5396200 (mod 8388608): B = 6216422482 (mod 9663676416), clock 30, endpoint 249218759 + 387420489 z. -/
def route978 : Chain :=
  ⟨⟨6216422482, 9663676416⟩, 30, [], 30⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6216422482 9663676416 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 5396527 (mod 8388608): B = 6216799186 (mod 9663676416), clock 30, endpoint 2243104751 + 3486784401 z. -/
def route979 : Chain :=
  ⟨⟨6216799186, 9663676416⟩, 30, [], 30⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6216799186 9663676416 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 5396693 (mod 8388608): B = 6216990418 (mod 9663676416), clock 30, endpoint 747724583 + 1162261467 z. -/
def route980 : Chain :=
  ⟨⟨6216990418, 9663676416⟩, 30, [], 30⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6216990418 9663676416 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 5397215 (mod 8388608): B = 6217591762 (mod 9663676416), clock 30, endpoint 747796907 + 1162261467 z. -/
def route981 : Chain :=
  ⟨⟨6217591762, 9663676416⟩, 30, [], 30⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6217591762 9663676416 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 5397503 (mod 8388608): B = 6217923538 (mod 9663676416), clock 30, endpoint 747836813 + 1162261467 z. -/
def route982 : Chain :=
  ⟨⟨6217923538, 9663676416⟩, 30, [], 30⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6217923538 9663676416 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 5397851 (mod 8388608): B = 6218324434 (mod 9663676416), clock 30, endpoint 27699446 + 43046721 z. -/
def route983 : Chain :=
  ⟨⟨6218324434, 9663676416⟩, 30, [], 30⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6218324434 9663676416 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 5398062 (mod 8388608): B = 6218567506 (mod 9663676416), clock 30, endpoint 249304754 + 387420489 z. -/
def route984 : Chain :=
  ⟨⟨6218567506, 9663676416⟩, 30, [], 30⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6218567506 9663676416 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 5398943 (mod 8388608): B = 6219582418 (mod 9663676416), clock 30, endpoint 748036325 + 1162261467 z. -/
def route985 : Chain :=
  ⟨⟨6219582418, 9663676416⟩, 30, [], 30⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6219582418 9663676416 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 5398963 (mod 8388608): B = 6219605458 (mod 9663676416), clock 30, endpoint 748039097 + 1162261467 z. -/
def route986 : Chain :=
  ⟨⟨6219605458, 9663676416⟩, 30, [], 30⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6219605458 9663676416 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 5399092 (mod 8388608): B = 6219754066 (mod 9663676416), clock 30, endpoint 748056971 + 1162261467 z. -/
def route987 : Chain :=
  ⟨⟨6219754066, 9663676416⟩, 30, [], 30⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6219754066 9663676416 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 5399954 (mod 8388608): B = 6220747090 (mod 9663676416), clock 30, endpoint 6733587611 + 10460353203 z. -/
def route988 : Chain :=
  ⟨⟨6220747090, 9663676416⟩, 30, [], 30⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6220747090 9663676416 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 5400404 (mod 8388608): B = 6221265490 (mod 9663676416), clock 30, endpoint 748238750 + 1162261467 z. -/
def route989 : Chain :=
  ⟨⟨6221265490, 9663676416⟩, 30, [], 30⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6221265490 9663676416 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 5400534 (mod 8388608): B = 6221415250 (mod 9663676416), clock 30, endpoint 748256762 + 1162261467 z. -/
def route990 : Chain :=
  ⟨⟨6221415250, 9663676416⟩, 30, [], 30⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6221415250 9663676416 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 5400776 (mod 8388608): B = 6221694034 (mod 9663676416), clock 30, endpoint 2244870875 + 3486784401 z. -/
def route991 : Chain :=
  ⟨⟨6221694034, 9663676416⟩, 30, [], 30⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6221694034 9663676416 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 5401030 (mod 8388608): B = 6221986642 (mod 9663676416), clock 30, endpoint 748325486 + 1162261467 z. -/
def route992 : Chain :=
  ⟨⟨6221986642, 9663676416⟩, 30, [], 30⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6221986642 9663676416 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 5401733 (mod 8388608): B = 6222796498 (mod 9663676416), clock 30, endpoint 249474296 + 387420489 z. -/
def route993 : Chain :=
  ⟨⟨6222796498, 9663676416⟩, 30, [], 30⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6222796498 9663676416 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 5401955 (mod 8388608): B = 6223052242 (mod 9663676416), clock 30, endpoint 27720506 + 43046721 z. -/
def route994 : Chain :=
  ⟨⟨6223052242, 9663676416⟩, 30, [], 30⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6223052242 9663676416 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 5402676 (mod 8388608): B = 6223882834 (mod 9663676416), clock 30, endpoint 2245660625 + 3486784401 z. -/
def route995 : Chain :=
  ⟨⟨6223882834, 9663676416⟩, 30, [], 30⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6223882834 9663676416 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 5402987 (mod 8388608): B = 6224241106 (mod 9663676416), clock 30, endpoint 249532211 + 387420489 z. -/
def route996 : Chain :=
  ⟨⟨6224241106, 9663676416⟩, 30, [], 30⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6224241106 9663676416 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 5403303 (mod 8388608): B = 6224605138 (mod 9663676416), clock 30, endpoint 748640414 + 1162261467 z. -/
def route997 : Chain :=
  ⟨⟨6224605138, 9663676416⟩, 30, [], 30⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6224605138 9663676416 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 5404317 (mod 8388608): B = 6225773266 (mod 9663676416), clock 30, endpoint 249593636 + 387420489 z. -/
def route998 : Chain :=
  ⟨⟨6225773266, 9663676416⟩, 30, [], 30⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6225773266 9663676416 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 5404371 (mod 8388608): B = 6225835474 (mod 9663676416), clock 30, endpoint 2246365163 + 3486784401 z. -/
def route999 : Chain :=
  ⟨⟨6225835474, 9663676416⟩, 30, [], 30⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6225835474 9663676416 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 5404466 (mod 8388608): B = 6225944914 (mod 9663676416), clock 30, endpoint 748801550 + 1162261467 z. -/
def route1000 : Chain :=
  ⟨⟨6225944914, 9663676416⟩, 30, [], 30⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6225944914 9663676416 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 5404585 (mod 8388608): B = 6226082002 (mod 9663676416), clock 30, endpoint 83202005 + 129140163 z. -/
def route1001 : Chain :=
  ⟨⟨6226082002, 9663676416⟩, 30, [], 30⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6226082002 9663676416 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 5404595 (mod 8388608): B = 6226093522 (mod 9663676416), clock 30, endpoint 748819424 + 1162261467 z. -/
def route1002 : Chain :=
  ⟨⟨6226093522, 9663676416⟩, 30, [], 30⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6226093522 9663676416 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 5404645 (mod 8388608): B = 6226151122 (mod 9663676416), clock 30, endpoint 748826351 + 1162261467 z. -/
def route1003 : Chain :=
  ⟨⟨6226151122, 9663676416⟩, 30, [], 30⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6226151122 9663676416 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 5405031 (mod 8388608): B = 6226595794 (mod 9663676416), clock 30, endpoint 748879832 + 1162261467 z. -/
def route1004 : Chain :=
  ⟨⟨6226595794, 9663676416⟩, 30, [], 30⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6226595794 9663676416 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 5405112 (mod 8388608): B = 6226689106 (mod 9663676416), clock 30, endpoint 748891055 + 1162261467 z. -/
def route1005 : Chain :=
  ⟨⟨6226689106, 9663676416⟩, 30, [], 30⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6226689106 9663676416 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 5405683 (mod 8388608): B = 6227346898 (mod 9663676416), clock 30, endpoint 249656723 + 387420489 z. -/
def route1006 : Chain :=
  ⟨⟨6227346898, 9663676416⟩, 30, [], 30⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6227346898 9663676416 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 5405735 (mod 8388608): B = 6227406802 (mod 9663676416), clock 30, endpoint 748977374 + 1162261467 z. -/
def route1007 : Chain :=
  ⟨⟨6227406802, 9663676416⟩, 30, [], 30⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6227406802 9663676416 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 5405959 (mod 8388608): B = 6227664850 (mod 9663676416), clock 30, endpoint 249669470 + 387420489 z. -/
def route1008 : Chain :=
  ⟨⟨6227664850, 9663676416⟩, 30, [], 30⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6227664850 9663676416 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 5406019 (mod 8388608): B = 6227733970 (mod 9663676416), clock 30, endpoint 749016722 + 1162261467 z. -/
def route1009 : Chain :=
  ⟨⟨6227733970, 9663676416⟩, 30, [], 30⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6227733970 9663676416 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 5406058 (mod 8388608): B = 6227778898 (mod 9663676416), clock 30, endpoint 249674042 + 387420489 z. -/
def route1010 : Chain :=
  ⟨⟨6227778898, 9663676416⟩, 30, [], 30⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6227778898 9663676416 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 5406134 (mod 8388608): B = 6227866450 (mod 9663676416), clock 30, endpoint 249677552 + 387420489 z. -/
def route1011 : Chain :=
  ⟨⟨6227866450, 9663676416⟩, 30, [], 30⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6227866450 9663676416 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 5406170 (mod 8388608): B = 6227907922 (mod 9663676416), clock 30, endpoint 2247112928 + 3486784401 z. -/
def route1012 : Chain :=
  ⟨⟨6227907922, 9663676416⟩, 30, [], 30⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6227907922 9663676416 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 5406518 (mod 8388608): B = 6228308818 (mod 9663676416), clock 30, endpoint 749085860 + 1162261467 z. -/
def route1013 : Chain :=
  ⟨⟨6228308818, 9663676416⟩, 30, [], 30⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6228308818 9663676416 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 5407207 (mod 8388608): B = 6229102546 (mod 9663676416), clock 30, endpoint 83242370 + 129140163 z. -/
def route1014 : Chain :=
  ⟨⟨6229102546, 9663676416⟩, 30, [], 30⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6229102546 9663676416 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 5407704 (mod 8388608): B = 6229675090 (mod 9663676416), clock 30, endpoint 6743251640 + 10460353203 z. -/
def route1015 : Chain :=
  ⟨⟨6229675090, 9663676416⟩, 30, [], 30⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6229675090 9663676416 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 5407749 (mod 8388608): B = 6229726930 (mod 9663676416), clock 30, endpoint 749256419 + 1162261467 z. -/
def route1016 : Chain :=
  ⟨⟨6229726930, 9663676416⟩, 30, [], 30⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6229726930 9663676416 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 5407801 (mod 8388608): B = 6229786834 (mod 9663676416), clock 30, endpoint 83251514 + 129140163 z. -/
def route1017 : Chain :=
  ⟨⟨6229786834, 9663676416⟩, 30, [], 30⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6229786834 9663676416 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 5407882 (mod 8388608): B = 6229880146 (mod 9663676416), clock 30, endpoint 249758282 + 387420489 z. -/
def route1018 : Chain :=
  ⟨⟨6229880146, 9663676416⟩, 30, [], 30⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6229880146 9663676416 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 5408453 (mod 8388608): B = 6230537938 (mod 9663676416), clock 30, endpoint 27753851 + 43046721 z. -/
def route1019 : Chain :=
  ⟨⟨6230537938, 9663676416⟩, 30, [], 30⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6230537938 9663676416 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 5408485 (mod 8388608): B = 6230574802 (mod 9663676416), clock 30, endpoint 83262044 + 129140163 z. -/
def route1020 : Chain :=
  ⟨⟨6230574802, 9663676416⟩, 30, [], 30⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6230574802 9663676416 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 5408903 (mod 8388608): B = 6231056338 (mod 9663676416), clock 30, endpoint 83268479 + 129140163 z. -/
def route1021 : Chain :=
  ⟨⟨6231056338, 9663676416⟩, 30, [], 30⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6231056338 9663676416 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 5408917 (mod 8388608): B = 6231072466 (mod 9663676416), clock 30, endpoint 83268695 + 129140163 z. -/
def route1022 : Chain :=
  ⟨⟨6231072466, 9663676416⟩, 30, [], 30⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6231072466 9663676416 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 5409577 (mod 8388608): B = 6231832786 (mod 9663676416), clock 30, endpoint 249836564 + 387420489 z. -/
def route1023 : Chain :=
  ⟨⟨6231832786, 9663676416⟩, 30, [], 30⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6231832786 9663676416 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 5409970 (mod 8388608): B = 6232285522 (mod 9663676416), clock 30, endpoint 2248692425 + 3486784401 z. -/
def route1024 : Chain :=
  ⟨⟨6232285522, 9663676416⟩, 30, [], 30⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6232285522 9663676416 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 5410383 (mod 8388608): B = 6232761298 (mod 9663676416), clock 30, endpoint 2248864094 + 3486784401 z. -/
def route1025 : Chain :=
  ⟨⟨6232761298, 9663676416⟩, 30, [], 30⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6232761298 9663676416 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 5410651 (mod 8388608): B = 6233070034 (mod 9663676416), clock 30, endpoint 83295389 + 129140163 z. -/
def route1026 : Chain :=
  ⟨⟨6233070034, 9663676416⟩, 30, [], 30⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6233070034 9663676416 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 5410772 (mod 8388608): B = 6233209426 (mod 9663676416), clock 30, endpoint 749675261 + 1162261467 z. -/
def route1027 : Chain :=
  ⟨⟨6233209426, 9663676416⟩, 30, [], 30⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6233209426 9663676416 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 5410892 (mod 8388608): B = 6233347666 (mod 9663676416), clock 30, endpoint 249897296 + 387420489 z. -/
def route1028 : Chain :=
  ⟨⟨6233347666, 9663676416⟩, 30, [], 30⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6233347666 9663676416 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 5411190 (mod 8388608): B = 6233690962 (mod 9663676416), clock 30, endpoint 83303687 + 129140163 z. -/
def route1029 : Chain :=
  ⟨⟨6233690962, 9663676416⟩, 30, [], 30⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6233690962 9663676416 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 5411311 (mod 8388608): B = 6233830354 (mod 9663676416), clock 30, endpoint 83305550 + 129140163 z. -/
def route1030 : Chain :=
  ⟨⟨6233830354, 9663676416⟩, 30, [], 30⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6233830354 9663676416 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 5411656 (mod 8388608): B = 6234227794 (mod 9663676416), clock 30, endpoint 749797742 + 1162261467 z. -/
def route1031 : Chain :=
  ⟨⟨6234227794, 9663676416⟩, 30, [], 30⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6234227794 9663676416 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 5411728 (mod 8388608): B = 6234310738 (mod 9663676416), clock 30, endpoint 249935906 + 387420489 z. -/
def route1032 : Chain :=
  ⟨⟨6234310738, 9663676416⟩, 30, [], 30⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6234310738 9663676416 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 5411967 (mod 8388608): B = 6234586066 (mod 9663676416), clock 30, endpoint 749840834 + 1162261467 z. -/
def route1033 : Chain :=
  ⟨⟨6234586066, 9663676416⟩, 30, [], 30⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6234586066 9663676416 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 5412080 (mod 8388608): B = 6234716242 (mod 9663676416), clock 30, endpoint 27772463 + 43046721 z. -/
def route1034 : Chain :=
  ⟨⟨6234716242, 9663676416⟩, 30, [], 30⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6234716242 9663676416 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 5412206 (mod 8388608): B = 6234861394 (mod 9663676416), clock 30, endpoint 749873945 + 1162261467 z. -/
def route1035 : Chain :=
  ⟨⟨6234861394, 9663676416⟩, 30, [], 30⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6234861394 9663676416 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 5412450 (mod 8388608): B = 6235142482 (mod 9663676416), clock 30, endpoint 249969251 + 387420489 z. -/
def route1036 : Chain :=
  ⟨⟨6235142482, 9663676416⟩, 30, [], 30⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6235142482 9663676416 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 5412594 (mod 8388608): B = 6235308370 (mod 9663676416), clock 30, endpoint 249975902 + 387420489 z. -/
def route1037 : Chain :=
  ⟨⟨6235308370, 9663676416⟩, 30, [], 30⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6235308370 9663676416 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 5412682 (mod 8388608): B = 6235409746 (mod 9663676416), clock 30, endpoint 2249819687 + 3486784401 z. -/
def route1038 : Chain :=
  ⟨⟨6235409746, 9663676416⟩, 30, [], 30⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6235409746 9663676416 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 5413450 (mod 8388608): B = 6236294482 (mod 9663676416), clock 30, endpoint 750046304 + 1162261467 z. -/
def route1039 : Chain :=
  ⟨⟨6236294482, 9663676416⟩, 30, [], 30⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6236294482 9663676416 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 5413617 (mod 8388608): B = 6236486866 (mod 9663676416), clock 30, endpoint 750069443 + 1162261467 z. -/
def route1040 : Chain :=
  ⟨⟨6236486866, 9663676416⟩, 30, [], 30⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6236486866 9663676416 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 5413966 (mod 8388608): B = 6236888914 (mod 9663676416), clock 30, endpoint 750117797 + 1162261467 z. -/
def route1041 : Chain :=
  ⟨⟨6236888914, 9663676416⟩, 30, [], 30⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6236888914 9663676416 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 5414039 (mod 8388608): B = 6236973010 (mod 9663676416), clock 30, endpoint 2250383735 + 3486784401 z. -/
def route1042 : Chain :=
  ⟨⟨6236973010, 9663676416⟩, 30, [], 30⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6236973010 9663676416 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 5414894 (mod 8388608): B = 6237957970 (mod 9663676416), clock 30, endpoint 750246374 + 1162261467 z. -/
def route1043 : Chain :=
  ⟨⟨6237957970, 9663676416⟩, 30, [], 30⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6237957970 9663676416 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 5415736 (mod 8388608): B = 6238927954 (mod 9663676416), clock 30, endpoint 83373671 + 129140163 z. -/
def route1044 : Chain :=
  ⟨⟨6238927954, 9663676416⟩, 30, [], 30⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6238927954 9663676416 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 5415758 (mod 8388608): B = 6238953298 (mod 9663676416), clock 30, endpoint 750366083 + 1162261467 z. -/
def route1045 : Chain :=
  ⟨⟨6238953298, 9663676416⟩, 30, [], 30⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6238953298 9663676416 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 5415800 (mod 8388608): B = 6239001682 (mod 9663676416), clock 30, endpoint 250123970 + 387420489 z. -/
def route1046 : Chain :=
  ⟨⟨6239001682, 9663676416⟩, 30, [], 30⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6239001682 9663676416 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 5415984 (mod 8388608): B = 6239213650 (mod 9663676416), clock 30, endpoint 27792497 + 43046721 z. -/
def route1047 : Chain :=
  ⟨⟨6239213650, 9663676416⟩, 30, [], 30⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6239213650 9663676416 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 5415986 (mod 8388608): B = 6239215954 (mod 9663676416), clock 30, endpoint 750397673 + 1162261467 z. -/
def route1048 : Chain :=
  ⟨⟨6239215954, 9663676416⟩, 30, [], 30⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6239215954 9663676416 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 5416024 (mod 8388608): B = 6239259730 (mod 9663676416), clock 30, endpoint 750402938 + 1162261467 z. -/
def route1049 : Chain :=
  ⟨⟨6239259730, 9663676416⟩, 30, [], 30⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6239259730 9663676416 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 5416178 (mod 8388608): B = 6239437138 (mod 9663676416), clock 30, endpoint 750424277 + 1162261467 z. -/
def route1050 : Chain :=
  ⟨⟨6239437138, 9663676416⟩, 30, [], 30⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6239437138 9663676416 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 5416464 (mod 8388608): B = 6239766610 (mod 9663676416), clock 30, endpoint 750463901 + 1162261467 z. -/
def route1051 : Chain :=
  ⟨⟨6239766610, 9663676416⟩, 30, [], 30⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6239766610 9663676416 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 5416806 (mod 8388608): B = 6240160594 (mod 9663676416), clock 30, endpoint 750511286 + 1162261467 z. -/
def route1052 : Chain :=
  ⟨⟨6240160594, 9663676416⟩, 30, [], 30⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6240160594 9663676416 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 5416908 (mod 8388608): B = 6240278098 (mod 9663676416), clock 30, endpoint 750525419 + 1162261467 z. -/
def route1053 : Chain :=
  ⟨⟨6240278098, 9663676416⟩, 30, [], 30⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6240278098 9663676416 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 5417064 (mod 8388608): B = 6240457810 (mod 9663676416), clock 30, endpoint 2251641098 + 3486784401 z. -/
def route1054 : Chain :=
  ⟨⟨6240457810, 9663676416⟩, 30, [], 30⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6240457810 9663676416 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 5417102 (mod 8388608): B = 6240501586 (mod 9663676416), clock 30, endpoint 2251656893 + 3486784401 z. -/
def route1055 : Chain :=
  ⟨⟨6240501586, 9663676416⟩, 30, [], 30⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6240501586 9663676416 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 5417598 (mod 8388608): B = 6241072978 (mod 9663676416), clock 30, endpoint 83402336 + 129140163 z. -/
def route1056 : Chain :=
  ⟨⟨6241072978, 9663676416⟩, 30, [], 30⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6241072978 9663676416 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 5418014 (mod 8388608): B = 6241552210 (mod 9663676416), clock 30, endpoint 2252035973 + 3486784401 z. -/
def route1057 : Chain :=
  ⟨⟨6241552210, 9663676416⟩, 30, [], 30⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6241552210 9663676416 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 5418054 (mod 8388608): B = 6241598290 (mod 9663676416), clock 30, endpoint 83409356 + 129140163 z. -/
def route1058 : Chain :=
  ⟨⟨6241598290, 9663676416⟩, 30, [], 30⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6241598290 9663676416 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 5419185 (mod 8388608): B = 6242901202 (mod 9663676416), clock 30, endpoint 750840902 + 1162261467 z. -/
def route1059 : Chain :=
  ⟨⟨6242901202, 9663676416⟩, 30, [], 30⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6242901202 9663676416 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 5419277 (mod 8388608): B = 6243007186 (mod 9663676416), clock 30, endpoint 83428184 + 129140163 z. -/
def route1060 : Chain :=
  ⟨⟨6243007186, 9663676416⟩, 30, [], 30⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6243007186 9663676416 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 5419655 (mod 8388608): B = 6243442642 (mod 9663676416), clock 30, endpoint 250302008 + 387420489 z. -/
def route1061 : Chain :=
  ⟨⟨6243442642, 9663676416⟩, 30, [], 30⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6243442642 9663676416 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 5419762 (mod 8388608): B = 6243565906 (mod 9663676416), clock 30, endpoint 2252762543 + 3486784401 z. -/
def route1062 : Chain :=
  ⟨⟨6243565906, 9663676416⟩, 30, [], 30⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6243565906 9663676416 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 5420402 (mod 8388608): B = 6244303186 (mod 9663676416), clock 30, endpoint 27815168 + 43046721 z. -/
def route1063 : Chain :=
  ⟨⟨6244303186, 9663676416⟩, 30, [], 30⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6244303186 9663676416 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 5420499 (mod 8388608): B = 6244414930 (mod 9663676416), clock 30, endpoint 250340987 + 387420489 z. -/
def route1064 : Chain :=
  ⟨⟨6244414930, 9663676416⟩, 30, [], 30⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6244414930 9663676416 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 5420831 (mod 8388608): B = 6244797394 (mod 9663676416), clock 30, endpoint 250356320 + 387420489 z. -/
def route1065 : Chain :=
  ⟨⟨6244797394, 9663676416⟩, 30, [], 30⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6244797394 9663676416 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 5420863 (mod 8388608): B = 6244834258 (mod 9663676416), clock 30, endpoint 751073393 + 1162261467 z. -/
def route1066 : Chain :=
  ⟨⟨6244834258, 9663676416⟩, 30, [], 30⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6244834258 9663676416 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 5421010 (mod 8388608): B = 6245003602 (mod 9663676416), clock 30, endpoint 751093760 + 1162261467 z. -/
def route1067 : Chain :=
  ⟨⟨6245003602, 9663676416⟩, 30, [], 30⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6245003602 9663676416 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 5421172 (mod 8388608): B = 6245190226 (mod 9663676416), clock 30, endpoint 751116206 + 1162261467 z. -/
def route1068 : Chain :=
  ⟨⟨6245190226, 9663676416⟩, 30, [], 30⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6245190226 9663676416 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 5421335 (mod 8388608): B = 6245378002 (mod 9663676416), clock 30, endpoint 250379597 + 387420489 z. -/
def route1069 : Chain :=
  ⟨⟨6245378002, 9663676416⟩, 30, [], 30⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6245378002 9663676416 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 5421485 (mod 8388608): B = 6245550802 (mod 9663676416), clock 30, endpoint 83462177 + 129140163 z. -/
def route1070 : Chain :=
  ⟨⟨6245550802, 9663676416⟩, 30, [], 30⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6245550802 9663676416 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 5421783 (mod 8388608): B = 6245894098 (mod 9663676416), clock 30, endpoint 250400288 + 387420489 z. -/
def route1071 : Chain :=
  ⟨⟨6245894098, 9663676416⟩, 30, [], 30⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6245894098 9663676416 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 5421816 (mod 8388608): B = 6245932114 (mod 9663676416), clock 30, endpoint 83467271 + 129140163 z. -/
def route1072 : Chain :=
  ⟨⟨6245932114, 9663676416⟩, 30, [], 30⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6245932114 9663676416 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 5422897 (mod 8388608): B = 6247177426 (mod 9663676416), clock 30, endpoint 751355210 + 1162261467 z. -/
def route1073 : Chain :=
  ⟨⟨6247177426, 9663676416⟩, 30, [], 30⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6247177426 9663676416 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 5423014 (mod 8388608): B = 6247312210 (mod 9663676416), clock 30, endpoint 751371419 + 1162261467 z. -/
def route1074 : Chain :=
  ⟨⟨6247312210, 9663676416⟩, 30, [], 30⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6247312210 9663676416 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 5423123 (mod 8388608): B = 6247437778 (mod 9663676416), clock 30, endpoint 6762478691 + 10460353203 z. -/
def route1075 : Chain :=
  ⟨⟨6247437778, 9663676416⟩, 30, [], 30⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6247437778 9663676416 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 5423551 (mod 8388608): B = 6247930834 (mod 9663676416), clock 30, endpoint 751445822 + 1162261467 z. -/
def route1076 : Chain :=
  ⟨⟨6247930834, 9663676416⟩, 30, [], 30⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6247930834 9663676416 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 5423587 (mod 8388608): B = 6247972306 (mod 9663676416), clock 30, endpoint 27831512 + 43046721 z. -/
def route1077 : Chain :=
  ⟨⟨6247972306, 9663676416⟩, 30, [], 30⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6247972306 9663676416 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 5423726 (mod 8388608): B = 6248132434 (mod 9663676416), clock 30, endpoint 6763230614 + 10460353203 z. -/
def route1078 : Chain :=
  ⟨⟨6248132434, 9663676416⟩, 30, [], 30⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6248132434 9663676416 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 5424087 (mod 8388608): B = 6248548306 (mod 9663676416), clock 30, endpoint 20291042315 + 31381059609 z. -/
def route1079 : Chain :=
  ⟨⟨6248548306, 9663676416⟩, 30, [], 30⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6248548306 9663676416 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 5425091 (mod 8388608): B = 6249704914 (mod 9663676416), clock 30, endpoint 83517689 + 129140163 z. -/
def route1080 : Chain :=
  ⟨⟨6249704914, 9663676416⟩, 30, [], 30⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6249704914 9663676416 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 5425303 (mod 8388608): B = 6249949138 (mod 9663676416), clock 30, endpoint 2255065697 + 3486784401 z. -/
def route1081 : Chain :=
  ⟨⟨6249949138, 9663676416⟩, 30, [], 30⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6249949138 9663676416 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 5426376 (mod 8388608): B = 6251185234 (mod 9663676416), clock 30, endpoint 751837232 + 1162261467 z. -/
def route1082 : Chain :=
  ⟨⟨6251185234, 9663676416⟩, 30, [], 30⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6251185234 9663676416 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 5426488 (mod 8388608): B = 6251314258 (mod 9663676416), clock 30, endpoint 250617584 + 387420489 z. -/
def route1083 : Chain :=
  ⟨⟨6251314258, 9663676416⟩, 30, [], 30⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6251314258 9663676416 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 5426792 (mod 8388608): B = 6251664466 (mod 9663676416), clock 30, endpoint 250631624 + 387420489 z. -/
def route1084 : Chain :=
  ⟨⟨6251664466, 9663676416⟩, 30, [], 30⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6251664466 9663676416 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 5426830 (mod 8388608): B = 6251708242 (mod 9663676416), clock 30, endpoint 250633379 + 387420489 z. -/
def route1085 : Chain :=
  ⟨⟨6251708242, 9663676416⟩, 30, [], 30⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6251708242 9663676416 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 5427207 (mod 8388608): B = 6252142546 (mod 9663676416), clock 30, endpoint 751952369 + 1162261467 z. -/
def route1086 : Chain :=
  ⟨⟨6252142546, 9663676416⟩, 30, [], 30⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6252142546 9663676416 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 5427279 (mod 8388608): B = 6252225490 (mod 9663676416), clock 30, endpoint 2255887037 + 3486784401 z. -/
def route1087 : Chain :=
  ⟨⟨6252225490, 9663676416⟩, 30, [], 30⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6252225490 9663676416 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 5427621 (mod 8388608): B = 6252619474 (mod 9663676416), clock 30, endpoint 2256029192 + 3486784401 z. -/
def route1088 : Chain :=
  ⟨⟨6252619474, 9663676416⟩, 30, [], 30⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6252619474 9663676416 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 5428114 (mod 8388608): B = 6253187410 (mod 9663676416), clock 30, endpoint 752078036 + 1162261467 z. -/
def route1089 : Chain :=
  ⟨⟨6253187410, 9663676416⟩, 30, [], 30⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6253187410 9663676416 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 5428152 (mod 8388608): B = 6253231186 (mod 9663676416), clock 30, endpoint 752083301 + 1162261467 z. -/
def route1090 : Chain :=
  ⟨⟨6253231186, 9663676416⟩, 30, [], 30⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6253231186 9663676416 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 5428522 (mod 8388608): B = 6253657426 (mod 9663676416), clock 30, endpoint 6769211087 + 10460353203 z. -/
def route1091 : Chain :=
  ⟨⟨6253657426, 9663676416⟩, 30, [], 30⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6253657426 9663676416 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 5428575 (mod 8388608): B = 6253718482 (mod 9663676416), clock 30, endpoint 752141909 + 1162261467 z. -/
def route1092 : Chain :=
  ⟨⟨6253718482, 9663676416⟩, 30, [], 30⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6253718482 9663676416 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 5428666 (mod 8388608): B = 6253823314 (mod 9663676416), clock 30, endpoint 2256463550 + 3486784401 z. -/
def route1093 : Chain :=
  ⟨⟨6253823314, 9663676416⟩, 30, [], 30⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6253823314 9663676416 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 5428738 (mod 8388608): B = 6253906258 (mod 9663676416), clock 30, endpoint 250721498 + 387420489 z. -/
def route1094 : Chain :=
  ⟨⟨6253906258, 9663676416⟩, 30, [], 30⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6253906258 9663676416 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 5429232 (mod 8388608): B = 6254475346 (mod 9663676416), clock 30, endpoint 250744313 + 387420489 z. -/
def route1095 : Chain :=
  ⟨⟨6254475346, 9663676416⟩, 30, [], 30⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6254475346 9663676416 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 5429297 (mod 8388608): B = 6254550226 (mod 9663676416), clock 30, endpoint 752241944 + 1162261467 z. -/
def route1096 : Chain :=
  ⟨⟨6254550226, 9663676416⟩, 30, [], 30⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6254550226 9663676416 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 5429715 (mod 8388608): B = 6255031762 (mod 9663676416), clock 30, endpoint 752299859 + 1162261467 z. -/
def route1097 : Chain :=
  ⟨⟨6255031762, 9663676416⟩, 30, [], 30⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6255031762 9663676416 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 5430067 (mod 8388608): B = 6255437266 (mod 9663676416), clock 30, endpoint 2257045886 + 3486784401 z. -/
def route1098 : Chain :=
  ⟨⟨6255437266, 9663676416⟩, 30, [], 30⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6255437266 9663676416 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 5430110 (mod 8388608): B = 6255486802 (mod 9663676416), clock 30, endpoint 752354588 + 1162261467 z. -/
def route1099 : Chain :=
  ⟨⟨6255486802, 9663676416⟩, 30, [], 30⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6255486802 9663676416 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 5430466 (mod 8388608): B = 6255896914 (mod 9663676416), clock 30, endpoint 83600435 + 129140163 z. -/
def route1100 : Chain :=
  ⟨⟨6255896914, 9663676416⟩, 30, [], 30⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6255896914 9663676416 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 5431238 (mod 8388608): B = 6256786258 (mod 9663676416), clock 30, endpoint 250836959 + 387420489 z. -/
def route1101 : Chain :=
  ⟨⟨6256786258, 9663676416⟩, 30, [], 30⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6256786258 9663676416 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 5431410 (mod 8388608): B = 6256984402 (mod 9663676416), clock 30, endpoint 752534705 + 1162261467 z. -/
def route1102 : Chain :=
  ⟨⟨6256984402, 9663676416⟩, 30, [], 30⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6256984402 9663676416 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 5432466 (mod 8388608): B = 6258200914 (mod 9663676416), clock 30, endpoint 752681018 + 1162261467 z. -/
def route1103 : Chain :=
  ⟨⟨6258200914, 9663676416⟩, 30, [], 30⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6258200914 9663676416 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 5433055 (mod 8388608): B = 6258879442 (mod 9663676416), clock 30, endpoint 250920875 + 387420489 z. -/
def route1104 : Chain :=
  ⟨⟨6258879442, 9663676416⟩, 30, [], 30⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6258879442 9663676416 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 5433304 (mod 8388608): B = 6259166290 (mod 9663676416), clock 30, endpoint 2258391368 + 3486784401 z. -/
def route1105 : Chain :=
  ⟨⟨6259166290, 9663676416⟩, 30, [], 30⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6259166290 9663676416 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 5433608 (mod 8388608): B = 6259516498 (mod 9663676416), clock 30, endpoint 2258517728 + 3486784401 z. -/
def route1106 : Chain :=
  ⟨⟨6259516498, 9663676416⟩, 30, [], 30⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6259516498 9663676416 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 5433720 (mod 8388608): B = 6259645522 (mod 9663676416), clock 30, endpoint 752854763 + 1162261467 z. -/
def route1107 : Chain :=
  ⟨⟨6259645522, 9663676416⟩, 30, [], 30⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6259645522 9663676416 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 5434645 (mod 8388608): B = 6260711122 (mod 9663676416), clock 30, endpoint 27888257 + 43046721 z. -/
def route1108 : Chain :=
  ⟨⟨6260711122, 9663676416⟩, 30, [], 30⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6260711122 9663676416 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 5434987 (mod 8388608): B = 6261105106 (mod 9663676416), clock 30, endpoint 27890012 + 43046721 z. -/
def route1109 : Chain :=
  ⟨⟨6261105106, 9663676416⟩, 30, [], 30⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6261105106 9663676416 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 5435384 (mod 8388608): B = 6261562450 (mod 9663676416), clock 30, endpoint 2259255935 + 3486784401 z. -/
def route1110 : Chain :=
  ⟨⟨6261562450, 9663676416⟩, 30, [], 30⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6261562450 9663676416 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 5436133 (mod 8388608): B = 6262425298 (mod 9663676416), clock 30, endpoint 251063030 + 387420489 z. -/
def route1111 : Chain :=
  ⟨⟨6262425298, 9663676416⟩, 30, [], 30⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6262425298 9663676416 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 5436145 (mod 8388608): B = 6262439122 (mod 9663676416), clock 30, endpoint 753190751 + 1162261467 z. -/
def route1112 : Chain :=
  ⟨⟨6262439122, 9663676416⟩, 30, [], 30⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6262439122 9663676416 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 5436331 (mod 8388608): B = 6262653394 (mod 9663676416), clock 30, endpoint 251072174 + 387420489 z. -/
def route1113 : Chain :=
  ⟨⟨6262653394, 9663676416⟩, 30, [], 30⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6262653394 9663676416 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 5436472 (mod 8388608): B = 6262815826 (mod 9663676416), clock 30, endpoint 753236057 + 1162261467 z. -/
def route1114 : Chain :=
  ⟨⟨6262815826, 9663676416⟩, 30, [], 30⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6262815826 9663676416 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 5436483 (mod 8388608): B = 6262828498 (mod 9663676416), clock 30, endpoint 251079194 + 387420489 z. -/
def route1115 : Chain :=
  ⟨⟨6262828498, 9663676416⟩, 30, [], 30⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6262828498 9663676416 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 5436563 (mod 8388608): B = 6262920658 (mod 9663676416), clock 30, endpoint 753248666 + 1162261467 z. -/
def route1116 : Chain :=
  ⟨⟨6262920658, 9663676416⟩, 30, [], 30⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6262920658 9663676416 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 5436589 (mod 8388608): B = 6262950610 (mod 9663676416), clock 30, endpoint 251084090 + 387420489 z. -/
def route1117 : Chain :=
  ⟨⟨6262950610, 9663676416⟩, 30, [], 30⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6262950610 9663676416 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 5436855 (mod 8388608): B = 6263257042 (mod 9663676416), clock 30, endpoint 251096375 + 387420489 z. -/
def route1118 : Chain :=
  ⟨⟨6263257042, 9663676416⟩, 30, [], 30⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6263257042 9663676416 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 5437167 (mod 8388608): B = 6263616466 (mod 9663676416), clock 30, endpoint 251110784 + 387420489 z. -/
def route1119 : Chain :=
  ⟨⟨6263616466, 9663676416⟩, 30, [], 30⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6263616466 9663676416 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 5437227 (mod 8388608): B = 6263685586 (mod 9663676416), clock 30, endpoint 753340664 + 1162261467 z. -/
def route1120 : Chain :=
  ⟨⟨6263685586, 9663676416⟩, 30, [], 30⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6263685586 9663676416 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 5437395 (mod 8388608): B = 6263879122 (mod 9663676416), clock 30, endpoint 251121314 + 387420489 z. -/
def route1121 : Chain :=
  ⟨⟨6263879122, 9663676416⟩, 30, [], 30⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6263879122 9663676416 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 5437615 (mod 8388608): B = 6264132562 (mod 9663676416), clock 30, endpoint 251131475 + 387420489 z. -/
def route1122 : Chain :=
  ⟨⟨6264132562, 9663676416⟩, 30, [], 30⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6264132562 9663676416 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 5437726 (mod 8388608): B = 6264260434 (mod 9663676416), clock 30, endpoint 753409802 + 1162261467 z. -/
def route1123 : Chain :=
  ⟨⟨6264260434, 9663676416⟩, 30, [], 30⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6264260434 9663676416 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 5437912 (mod 8388608): B = 6264474706 (mod 9663676416), clock 30, endpoint 251145191 + 387420489 z. -/
def route1124 : Chain :=
  ⟨⟨6264474706, 9663676416⟩, 30, [], 30⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6264474706 9663676416 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 5438079 (mod 8388608): B = 6264667090 (mod 9663676416), clock 30, endpoint 251152904 + 387420489 z. -/
def route1125 : Chain :=
  ⟨⟨6264667090, 9663676416⟩, 30, [], 30⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6264667090 9663676416 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 5438231 (mod 8388608): B = 6264842194 (mod 9663676416), clock 30, endpoint 251159924 + 387420489 z. -/
def route1126 : Chain :=
  ⟨⟨6264842194, 9663676416⟩, 30, [], 30⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6264842194 9663676416 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 5438442 (mod 8388608): B = 6265085266 (mod 9663676416), clock 30, endpoint 2260527014 + 3486784401 z. -/
def route1127 : Chain :=
  ⟨⟨6265085266, 9663676416⟩, 30, [], 30⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6265085266 9663676416 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 5438553 (mod 8388608): B = 6265213138 (mod 9663676416), clock 30, endpoint 83724932 + 129140163 z. -/
def route1128 : Chain :=
  ⟨⟨6265213138, 9663676416⟩, 30, [], 30⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6265213138 9663676416 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 5438767 (mod 8388608): B = 6265459666 (mod 9663676416), clock 30, endpoint 753554036 + 1162261467 z. -/
def route1129 : Chain :=
  ⟨⟨6265459666, 9663676416⟩, 30, [], 30⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6265459666 9663676416 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 5440425 (mod 8388608): B = 6267369682 (mod 9663676416), clock 30, endpoint 251261252 + 387420489 z. -/
def route1130 : Chain :=
  ⟨⟨6267369682, 9663676416⟩, 30, [], 30⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6267369682 9663676416 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 5440546 (mod 8388608): B = 6267509074 (mod 9663676416), clock 30, endpoint 6784204673 + 10460353203 z. -/
def route1131 : Chain :=
  ⟨⟨6267509074, 9663676416⟩, 30, [], 30⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6267509074 9663676416 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 5440627 (mod 8388608): B = 6267602386 (mod 9663676416), clock 30, endpoint 753811742 + 1162261467 z. -/
def route1132 : Chain :=
  ⟨⟨6267602386, 9663676416⟩, 30, [], 30⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6267602386 9663676416 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 5440959 (mod 8388608): B = 6267984850 (mod 9663676416), clock 30, endpoint 251285915 + 387420489 z. -/
def route1133 : Chain :=
  ⟨⟨6267984850, 9663676416⟩, 30, [], 30⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6267984850 9663676416 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 5441643 (mod 8388608): B = 6268772818 (mod 9663676416), clock 30, endpoint 251317505 + 387420489 z. -/
def route1134 : Chain :=
  ⟨⟨6268772818, 9663676416⟩, 30, [], 30⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6268772818 9663676416 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 5441695 (mod 8388608): B = 6268832722 (mod 9663676416), clock 30, endpoint 2261879147 + 3486784401 z. -/
def route1135 : Chain :=
  ⟨⟨6268832722, 9663676416⟩, 30, [], 30⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6268832722 9663676416 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 5441714 (mod 8388608): B = 6268854610 (mod 9663676416), clock 30, endpoint 753962348 + 1162261467 z. -/
def route1136 : Chain :=
  ⟨⟨6268854610, 9663676416⟩, 30, [], 30⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6268854610 9663676416 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 5441949 (mod 8388608): B = 6269125330 (mod 9663676416), clock 30, endpoint 83777213 + 129140163 z. -/
def route1137 : Chain :=
  ⟨⟨6269125330, 9663676416⟩, 30, [], 30⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6269125330 9663676416 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 5442201 (mod 8388608): B = 6269415634 (mod 9663676416), clock 30, endpoint 83781092 + 129140163 z. -/
def route1138 : Chain :=
  ⟨⟨6269415634, 9663676416⟩, 30, [], 30⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6269415634 9663676416 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 5442543 (mod 8388608): B = 6269809618 (mod 9663676416), clock 30, endpoint 83786357 + 129140163 z. -/
def route1139 : Chain :=
  ⟨⟨6269809618, 9663676416⟩, 30, [], 30⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6269809618 9663676416 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 5442624 (mod 8388608): B = 6269902930 (mod 9663676416), clock 30, endpoint 251362811 + 387420489 z. -/
def route1140 : Chain :=
  ⟨⟨6269902930, 9663676416⟩, 30, [], 30⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6269902930 9663676416 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 5442648 (mod 8388608): B = 6269930578 (mod 9663676416), clock 30, endpoint 754091756 + 1162261467 z. -/
def route1141 : Chain :=
  ⟨⟨6269930578, 9663676416⟩, 30, [], 30⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6269930578 9663676416 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 5442693 (mod 8388608): B = 6269982418 (mod 9663676416), clock 30, endpoint 2262293975 + 3486784401 z. -/
def route1142 : Chain :=
  ⟨⟨6269982418, 9663676416⟩, 30, [], 30⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6269982418 9663676416 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 5443011 (mod 8388608): B = 6270348754 (mod 9663676416), clock 30, endpoint 251380685 + 387420489 z. -/
def route1143 : Chain :=
  ⟨⟨6270348754, 9663676416⟩, 30, [], 30⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6270348754 9663676416 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 5443039 (mod 8388608): B = 6270381010 (mod 9663676416), clock 30, endpoint 754145930 + 1162261467 z. -/
def route1144 : Chain :=
  ⟨⟨6270381010, 9663676416⟩, 30, [], 30⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6270381010 9663676416 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 5443111 (mod 8388608): B = 6270463954 (mod 9663676416), clock 30, endpoint 2262467720 + 3486784401 z. -/
def route1145 : Chain :=
  ⟨⟨6270463954, 9663676416⟩, 30, [], 30⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6270463954 9663676416 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 5443417 (mod 8388608): B = 6270816466 (mod 9663676416), clock 30, endpoint 83799812 + 129140163 z. -/
def route1146 : Chain :=
  ⟨⟨6270816466, 9663676416⟩, 30, [], 30⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6270816466 9663676416 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 5443759 (mod 8388608): B = 6271210450 (mod 9663676416), clock 30, endpoint 83805077 + 129140163 z. -/
def route1147 : Chain :=
  ⟨⟨6271210450, 9663676416⟩, 30, [], 30⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6271210450 9663676416 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 5444037 (mod 8388608): B = 6271530706 (mod 9663676416), clock 30, endpoint 251428070 + 387420489 z. -/
def route1148 : Chain :=
  ⟨⟨6271530706, 9663676416⟩, 30, [], 30⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6271530706 9663676416 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 5444222 (mod 8388608): B = 6271743826 (mod 9663676416), clock 30, endpoint 754309838 + 1162261467 z. -/
def route1149 : Chain :=
  ⟨⟨6271743826, 9663676416⟩, 30, [], 30⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6271743826 9663676416 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 5444336 (mod 8388608): B = 6271875154 (mod 9663676416), clock 30, endpoint 83813960 + 129140163 z. -/
def route1150 : Chain :=
  ⟨⟨6271875154, 9663676416⟩, 30, [], 30⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6271875154 9663676416 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 5444456 (mod 8388608): B = 6272013394 (mod 9663676416), clock 30, endpoint 251447420 + 387420489 z. -/
def route1151 : Chain :=
  ⟨⟨6272013394, 9663676416⟩, 30, [], 30⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6272013394 9663676416 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 5444696 (mod 8388608): B = 6272289874 (mod 9663676416), clock 30, endpoint 6789379601 + 10460353203 z. -/
def route1152 : Chain :=
  ⟨⟨6272289874, 9663676416⟩, 30, [], 30⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6272289874 9663676416 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 5444787 (mod 8388608): B = 6272394706 (mod 9663676416), clock 30, endpoint 754388120 + 1162261467 z. -/
def route1153 : Chain :=
  ⟨⟨6272394706, 9663676416⟩, 30, [], 30⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6272394706 9663676416 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 5444999 (mod 8388608): B = 6272638930 (mod 9663676416), clock 30, endpoint 754417496 + 1162261467 z. -/
def route1154 : Chain :=
  ⟨⟨6272638930, 9663676416⟩, 30, [], 30⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6272638930 9663676416 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 5445368 (mod 8388608): B = 6273064018 (mod 9663676416), clock 30, endpoint 251489540 + 387420489 z. -/
def route1155 : Chain :=
  ⟨⟨6273064018, 9663676416⟩, 30, [], 30⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6273064018 9663676416 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 5445702 (mod 8388608): B = 6273448786 (mod 9663676416), clock 30, endpoint 251504966 + 387420489 z. -/
def route1156 : Chain :=
  ⟨⟨6273448786, 9663676416⟩, 30, [], 30⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6273448786 9663676416 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 5445737 (mod 8388608): B = 6273489106 (mod 9663676416), clock 30, endpoint 754519745 + 1162261467 z. -/
def route1157 : Chain :=
  ⟨⟨6273489106, 9663676416⟩, 30, [], 30⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6273489106 9663676416 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 5445808 (mod 8388608): B = 6273570898 (mod 9663676416), clock 30, endpoint 754529582 + 1162261467 z. -/
def route1158 : Chain :=
  ⟨⟨6273570898, 9663676416⟩, 30, [], 30⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6273570898 9663676416 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 5446151 (mod 8388608): B = 6273966034 (mod 9663676416), clock 30, endpoint 251525702 + 387420489 z. -/
def route1159 : Chain :=
  ⟨⟨6273966034, 9663676416⟩, 30, [], 30⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6273966034 9663676416 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 5446298 (mod 8388608): B = 6274135378 (mod 9663676416), clock 30, endpoint 83844164 + 129140163 z. -/
def route1160 : Chain :=
  ⟨⟨6274135378, 9663676416⟩, 30, [], 30⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6274135378 9663676416 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 5446311 (mod 8388608): B = 6274150354 (mod 9663676416), clock 30, endpoint 2263797821 + 3486784401 z. -/
def route1161 : Chain :=
  ⟨⟨6274150354, 9663676416⟩, 30, [], 30⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6274150354 9663676416 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 5446419 (mod 8388608): B = 6274274770 (mod 9663676416), clock 30, endpoint 83846027 + 129140163 z. -/
def route1162 : Chain :=
  ⟨⟨6274274770, 9663676416⟩, 30, [], 30⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6274274770 9663676416 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 5447384 (mod 8388608): B = 6275386450 (mod 9663676416), clock 30, endpoint 754747940 + 1162261467 z. -/
def route1163 : Chain :=
  ⟨⟨6275386450, 9663676416⟩, 30, [], 30⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6275386450 9663676416 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 5447519 (mod 8388608): B = 6275541970 (mod 9663676416), clock 30, endpoint 251588882 + 387420489 z. -/
def route1164 : Chain :=
  ⟨⟨6275541970, 9663676416⟩, 30, [], 30⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6275541970 9663676416 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 5447628 (mod 8388608): B = 6275667538 (mod 9663676416), clock 30, endpoint 83864639 + 129140163 z. -/
def route1165 : Chain :=
  ⟨⟨6275667538, 9663676416⟩, 30, [], 30⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6275667538 9663676416 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 5448334 (mod 8388608): B = 6276480850 (mod 9663676416), clock 30, endpoint 754879565 + 1162261467 z. -/
def route1166 : Chain :=
  ⟨⟨6276480850, 9663676416⟩, 30, [], 30⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6276480850 9663676416 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 5448448 (mod 8388608): B = 6276612178 (mod 9663676416), clock 30, endpoint 754895360 + 1162261467 z. -/
def route1167 : Chain :=
  ⟨⟨6276612178, 9663676416⟩, 30, [], 30⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6276612178 9663676416 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 5448469 (mod 8388608): B = 6276636370 (mod 9663676416), clock 30, endpoint 2264694815 + 3486784401 z. -/
def route1168 : Chain :=
  ⟨⟨6276636370, 9663676416⟩, 30, [], 30⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6276636370 9663676416 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 5449198 (mod 8388608): B = 6277476178 (mod 9663676416), clock 30, endpoint 754999274 + 1162261467 z. -/
def route1169 : Chain :=
  ⟨⟨6277476178, 9663676416⟩, 30, [], 30⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6277476178 9663676416 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 5449209 (mod 8388608): B = 6277488850 (mod 9663676416), clock 30, endpoint 27962993 + 43046721 z. -/
def route1170 : Chain :=
  ⟨⟨6277488850, 9663676416⟩, 30, [], 30⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6277488850 9663676416 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 5449262 (mod 8388608): B = 6277549906 (mod 9663676416), clock 30, endpoint 83889794 + 129140163 z. -/
def route1171 : Chain :=
  ⟨⟨6277549906, 9663676416⟩, 30, [], 30⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6277549906 9663676416 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 5450065 (mod 8388608): B = 6278474962 (mod 9663676416), clock 30, endpoint 251706467 + 387420489 z. -/
def route1172 : Chain :=
  ⟨⟨6278474962, 9663676416⟩, 30, [], 30⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6278474962 9663676416 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 5451091 (mod 8388608): B = 6279656914 (mod 9663676416), clock 30, endpoint 251753852 + 387420489 z. -/
def route1173 : Chain :=
  ⟨⟨6279656914, 9663676416⟩, 30, [], 30⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6279656914 9663676416 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 5451457 (mod 8388608): B = 6280078546 (mod 9663676416), clock 30, endpoint 755312264 + 1162261467 z. -/
def route1174 : Chain :=
  ⟨⟨6280078546, 9663676416⟩, 30, [], 30⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6280078546 9663676416 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 5451737 (mod 8388608): B = 6280401106 (mod 9663676416), clock 30, endpoint 251783687 + 387420489 z. -/
def route1175 : Chain :=
  ⟨⟨6280401106, 9663676416⟩, 30, [], 30⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6280401106 9663676416 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 5451997 (mod 8388608): B = 6280700626 (mod 9663676416), clock 30, endpoint 27977300 + 43046721 z. -/
def route1176 : Chain :=
  ⟨⟨6280700626, 9663676416⟩, 30, [], 30⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6280700626 9663676416 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 5452342 (mod 8388608): B = 6281098066 (mod 9663676416), clock 30, endpoint 755434883 + 1162261467 z. -/
def route1177 : Chain :=
  ⟨⟨6281098066, 9663676416⟩, 30, [], 30⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6281098066 9663676416 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 5452418 (mod 8388608): B = 6281185618 (mod 9663676416), clock 30, endpoint 755445413 + 1162261467 z. -/
def route1178 : Chain :=
  ⟨⟨6281185618, 9663676416⟩, 30, [], 30⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6281185618 9663676416 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 5452651 (mod 8388608): B = 6281454034 (mod 9663676416), clock 30, endpoint 83941967 + 129140163 z. -/
def route1179 : Chain :=
  ⟨⟨6281454034, 9663676416⟩, 30, [], 30⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6281454034 9663676416 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 5452798 (mod 8388608): B = 6281623378 (mod 9663676416), clock 30, endpoint 755498063 + 1162261467 z. -/
def route1180 : Chain :=
  ⟨⟨6281623378, 9663676416⟩, 30, [], 30⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6281623378 9663676416 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 5452847 (mod 8388608): B = 6281679826 (mod 9663676416), clock 30, endpoint 251834951 + 387420489 z. -/
def route1181 : Chain :=
  ⟨⟨6281679826, 9663676416⟩, 30, [], 30⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6281679826 9663676416 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 5452954 (mod 8388608): B = 6281803090 (mod 9663676416), clock 30, endpoint 2266559030 + 3486784401 z. -/
def route1182 : Chain :=
  ⟨⟨6281803090, 9663676416⟩, 30, [], 30⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6281803090 9663676416 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 5453029 (mod 8388608): B = 6281889490 (mod 9663676416), clock 30, endpoint 251843357 + 387420489 z. -/
def route1183 : Chain :=
  ⟨⟨6281889490, 9663676416⟩, 30, [], 30⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6281889490 9663676416 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 5453157 (mod 8388608): B = 6282036946 (mod 9663676416), clock 30, endpoint 251849270 + 387420489 z. -/
def route1184 : Chain :=
  ⟨⟨6282036946, 9663676416⟩, 30, [], 30⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6282036946 9663676416 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 5453447 (mod 8388608): B = 6282371026 (mod 9663676416), clock 30, endpoint 251862662 + 387420489 z. -/
def route1185 : Chain :=
  ⟨⟨6282371026, 9663676416⟩, 30, [], 30⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6282371026 9663676416 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 5453797 (mod 8388608): B = 6282774226 (mod 9663676416), clock 30, endpoint 251878826 + 387420489 z. -/
def route1186 : Chain :=
  ⟨⟨6282774226, 9663676416⟩, 30, [], 30⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6282774226 9663676416 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 5454063 (mod 8388608): B = 6283080658 (mod 9663676416), clock 30, endpoint 251891111 + 387420489 z. -/
def route1187 : Chain :=
  ⟨⟨6283080658, 9663676416⟩, 30, [], 30⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6283080658 9663676416 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 5454238 (mod 8388608): B = 6283282258 (mod 9663676416), clock 30, endpoint 251899193 + 387420489 z. -/
def route1188 : Chain :=
  ⟨⟨6283282258, 9663676416⟩, 30, [], 30⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6283282258 9663676416 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 5454385 (mod 8388608): B = 6283451602 (mod 9663676416), clock 30, endpoint 83968661 + 129140163 z. -/
def route1189 : Chain :=
  ⟨⟨6283451602, 9663676416⟩, 30, [], 30⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6283451602 9663676416 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 5455045 (mod 8388608): B = 6284211922 (mod 9663676416), clock 30, endpoint 83978822 + 129140163 z. -/
def route1190 : Chain :=
  ⟨⟨6284211922, 9663676416⟩, 30, [], 30⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6284211922 9663676416 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 5455770 (mod 8388608): B = 6285047122 (mod 9663676416), clock 30, endpoint 755909840 + 1162261467 z. -/
def route1191 : Chain :=
  ⟨⟨6285047122, 9663676416⟩, 30, [], 30⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6285047122 9663676416 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 5457375 (mod 8388608): B = 6286896082 (mod 9663676416), clock 30, endpoint 2268396650 + 3486784401 z. -/
def route1192 : Chain :=
  ⟨⟨6286896082, 9663676416⟩, 30, [], 30⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6286896082 9663676416 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 5457379 (mod 8388608): B = 6286900690 (mod 9663676416), clock 30, endpoint 9334973 + 14348907 z. -/
def route1193 : Chain :=
  ⟨⟨6286900690, 9663676416⟩, 30, [], 30⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6286900690 9663676416 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 5457475 (mod 8388608): B = 6287011282 (mod 9663676416), clock 30, endpoint 252048692 + 387420489 z. -/
def route1194 : Chain :=
  ⟨⟨6287011282, 9663676416⟩, 30, [], 30⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6287011282 9663676416 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 5458990 (mod 8388608): B = 6288756562 (mod 9663676416), clock 30, endpoint 756355979 + 1162261467 z. -/
def route1195 : Chain :=
  ⟨⟨6288756562, 9663676416⟩, 30, [], 30⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6288756562 9663676416 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 5459300 (mod 8388608): B = 6289113682 (mod 9663676416), clock 30, endpoint 252132977 + 387420489 z. -/
def route1196 : Chain :=
  ⟨⟨6289113682, 9663676416⟩, 30, [], 30⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6289113682 9663676416 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 5459406 (mod 8388608): B = 6289235794 (mod 9663676416), clock 30, endpoint 252137873 + 387420489 z. -/
def route1197 : Chain :=
  ⟨⟨6289235794, 9663676416⟩, 30, [], 30⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6289235794 9663676416 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 5459870 (mod 8388608): B = 6289770322 (mod 9663676416), clock 30, endpoint 252159302 + 387420489 z. -/
def route1198 : Chain :=
  ⟨⟨6289770322, 9663676416⟩, 30, [], 30⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6289770322 9663676416 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 5460199 (mod 8388608): B = 6290149330 (mod 9663676416), clock 30, endpoint 84058166 + 129140163 z. -/
def route1199 : Chain :=
  ⟨⟨6290149330, 9663676416⟩, 30, [], 30⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6290149330 9663676416 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 5460288 (mod 8388608): B = 6290251858 (mod 9663676416), clock 30, endpoint 252178607 + 387420489 z. -/
def route1200 : Chain :=
  ⟨⟨6290251858, 9663676416⟩, 30, [], 30⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6290251858 9663676416 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 5460351 (mod 8388608): B = 6290324434 (mod 9663676416), clock 30, endpoint 84060506 + 129140163 z. -/
def route1201 : Chain :=
  ⟨⟨6290324434, 9663676416⟩, 30, [], 30⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6290324434 9663676416 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 5460376 (mod 8388608): B = 6290353234 (mod 9663676416), clock 30, endpoint 6808932110 + 10460353203 z. -/
def route1202 : Chain :=
  ⟨⟨6290353234, 9663676416⟩, 30, [], 30⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6290353234 9663676416 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 5460406 (mod 8388608): B = 6290387794 (mod 9663676416), clock 30, endpoint 756552170 + 1162261467 z. -/
def route1203 : Chain :=
  ⟨⟨6290387794, 9663676416⟩, 30, [], 30⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6290387794 9663676416 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 5460495 (mod 8388608): B = 6290490322 (mod 9663676416), clock 30, endpoint 28020908 + 43046721 z. -/
def route1204 : Chain :=
  ⟨⟨6290490322, 9663676416⟩, 30, [], 30⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6290490322 9663676416 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 5460999 (mod 8388608): B = 6291070930 (mod 9663676416), clock 30, endpoint 756634331 + 1162261467 z. -/
def route1205 : Chain :=
  ⟨⟨6291070930, 9663676416⟩, 30, [], 30⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6291070930 9663676416 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 5461048 (mod 8388608): B = 6291127378 (mod 9663676416), clock 30, endpoint 252213707 + 387420489 z. -/
def route1206 : Chain :=
  ⟨⟨6291127378, 9663676416⟩, 30, [], 30⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6291127378 9663676416 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 5461983 (mod 8388608): B = 6292204498 (mod 9663676416), clock 30, endpoint 252256889 + 387420489 z. -/
def route1207 : Chain :=
  ⟨⟨6292204498, 9663676416⟩, 30, [], 30⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6292204498 9663676416 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 5462434 (mod 8388608): B = 6292724050 (mod 9663676416), clock 30, endpoint 84092573 + 129140163 z. -/
def route1208 : Chain :=
  ⟨⟨6292724050, 9663676416⟩, 30, [], 30⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6292724050 9663676416 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 5462519 (mod 8388608): B = 6292821970 (mod 9663676416), clock 30, endpoint 756844931 + 1162261467 z. -/
def route1209 : Chain :=
  ⟨⟨6292821970, 9663676416⟩, 30, [], 30⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6292821970 9663676416 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 5463074 (mod 8388608): B = 6293461330 (mod 9663676416), clock 30, endpoint 756921827 + 1162261467 z. -/
def route1210 : Chain :=
  ⟨⟨6293461330, 9663676416⟩, 30, [], 30⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6293461330 9663676416 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 5463518 (mod 8388608): B = 6293972818 (mod 9663676416), clock 30, endpoint 252327782 + 387420489 z. -/
def route1211 : Chain :=
  ⟨⟨6293972818, 9663676416⟩, 30, [], 30⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6293972818 9663676416 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 5463634 (mod 8388608): B = 6294106450 (mod 9663676416), clock 30, endpoint 756999416 + 1162261467 z. -/
def route1212 : Chain :=
  ⟨⟨6294106450, 9663676416⟩, 30, [], 30⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6294106450 9663676416 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 5463726 (mod 8388608): B = 6294212434 (mod 9663676416), clock 30, endpoint 84112463 + 129140163 z. -/
def route1213 : Chain :=
  ⟨⟨6294212434, 9663676416⟩, 30, [], 30⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6294212434 9663676416 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 5463801 (mod 8388608): B = 6294298834 (mod 9663676416), clock 30, endpoint 28037873 + 43046721 z. -/
def route1214 : Chain :=
  ⟨⟨6294298834, 9663676416⟩, 30, [], 30⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6294298834 9663676416 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 5464074 (mod 8388608): B = 6294613330 (mod 9663676416), clock 30, endpoint 757060379 + 1162261467 z. -/
def route1215 : Chain :=
  ⟨⟨6294613330, 9663676416⟩, 30, [], 30⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6294613330 9663676416 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 5465012 (mod 8388608): B = 6295693906 (mod 9663676416), clock 30, endpoint 757190342 + 1162261467 z. -/
def route1216 : Chain :=
  ⟨⟨6295693906, 9663676416⟩, 30, [], 30⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6295693906 9663676416 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 5465061 (mod 8388608): B = 6295750354 (mod 9663676416), clock 30, endpoint 252399044 + 387420489 z. -/
def route1217 : Chain :=
  ⟨⟨6295750354, 9663676416⟩, 30, [], 30⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6295750354 9663676416 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 5465327 (mod 8388608): B = 6296056786 (mod 9663676416), clock 30, endpoint 2271701963 + 3486784401 z. -/
def route1218 : Chain :=
  ⟨⟨6296056786, 9663676416⟩, 30, [], 30⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6296056786 9663676416 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 5465714 (mod 8388608): B = 6296502610 (mod 9663676416), clock 30, endpoint 757287605 + 1162261467 z. -/
def route1219 : Chain :=
  ⟨⟨6296502610, 9663676416⟩, 30, [], 30⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6296502610 9663676416 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 5466309 (mod 8388608): B = 6297188050 (mod 9663676416), clock 30, endpoint 28050743 + 43046721 z. -/
def route1220 : Chain :=
  ⟨⟨6297188050, 9663676416⟩, 30, [], 30⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6297188050 9663676416 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 5466937 (mod 8388608): B = 6297911506 (mod 9663676416), clock 30, endpoint 252485687 + 387420489 z. -/
def route1221 : Chain :=
  ⟨⟨6297911506, 9663676416⟩, 30, [], 30⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6297911506 9663676416 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 5467087 (mod 8388608): B = 6298084306 (mod 9663676416), clock 30, endpoint 6817300544 + 10460353203 z. -/
def route1222 : Chain :=
  ⟨⟨6298084306, 9663676416⟩, 30, [], 30⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6298084306 9663676416 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 5467395 (mod 8388608): B = 6298439122 (mod 9663676416), clock 30, endpoint 2272561535 + 3486784401 z. -/
def route1223 : Chain :=
  ⟨⟨6298439122, 9663676416⟩, 30, [], 30⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6298439122 9663676416 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 5467493 (mod 8388608): B = 6298552018 (mod 9663676416), clock 30, endpoint 252511364 + 387420489 z. -/
def route1224 : Chain :=
  ⟨⟨6298552018, 9663676416⟩, 30, [], 30⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6298552018 9663676416 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 5467495 (mod 8388608): B = 6298554322 (mod 9663676416), clock 30, endpoint 757534367 + 1162261467 z. -/
def route1225 : Chain :=
  ⟨⟨6298554322, 9663676416⟩, 30, [], 30⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6298554322 9663676416 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 5467729 (mod 8388608): B = 6298823890 (mod 9663676416), clock 30, endpoint 252522263 + 387420489 z. -/
def route1226 : Chain :=
  ⟨⟨6298823890, 9663676416⟩, 30, [], 30⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6298823890 9663676416 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 5467999 (mod 8388608): B = 6299134930 (mod 9663676416), clock 30, endpoint 757604198 + 1162261467 z. -/
def route1227 : Chain :=
  ⟨⟨6299134930, 9663676416⟩, 30, [], 30⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6299134930 9663676416 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 5468174 (mod 8388608): B = 6299336530 (mod 9663676416), clock 30, endpoint 757628444 + 1162261467 z. -/
def route1228 : Chain :=
  ⟨⟨6299336530, 9663676416⟩, 30, [], 30⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6299336530 9663676416 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 5468261 (mod 8388608): B = 6299436754 (mod 9663676416), clock 30, endpoint 252546833 + 387420489 z. -/
def route1229 : Chain :=
  ⟨⟨6299436754, 9663676416⟩, 30, [], 30⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6299436754 9663676416 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 5468265 (mod 8388608): B = 6299441362 (mod 9663676416), clock 30, endpoint 757641053 + 1162261467 z. -/
def route1230 : Chain :=
  ⟨⟨6299441362, 9663676416⟩, 30, [], 30⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6299441362 9663676416 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 5468481 (mod 8388608): B = 6299690194 (mod 9663676416), clock 30, endpoint 252556994 + 387420489 z. -/
def route1231 : Chain :=
  ⟨⟨6299690194, 9663676416⟩, 30, [], 30⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6299690194 9663676416 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 5468625 (mod 8388608): B = 6299856082 (mod 9663676416), clock 30, endpoint 757690931 + 1162261467 z. -/
def route1232 : Chain :=
  ⟨⟨6299856082, 9663676416⟩, 30, [], 30⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6299856082 9663676416 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 5468647 (mod 8388608): B = 6299881426 (mod 9663676416), clock 30, endpoint 252564662 + 387420489 z. -/
def route1233 : Chain :=
  ⟨⟨6299881426, 9663676416⟩, 30, [], 30⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6299881426 9663676416 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 5468823 (mod 8388608): B = 6300084178 (mod 9663676416), clock 30, endpoint 252572789 + 387420489 z. -/
def route1234 : Chain :=
  ⟨⟨6300084178, 9663676416⟩, 30, [], 30⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6300084178 9663676416 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 5468831 (mod 8388608): B = 6300093394 (mod 9663676416), clock 30, endpoint 252573158 + 387420489 z. -/
def route1235 : Chain :=
  ⟨⟨6300093394, 9663676416⟩, 30, [], 30⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6300093394 9663676416 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 5468939 (mod 8388608): B = 6300217810 (mod 9663676416), clock 30, endpoint 84192716 + 129140163 z. -/
def route1236 : Chain :=
  ⟨⟨6300217810, 9663676416⟩, 30, [], 30⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6300217810 9663676416 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 5469086 (mod 8388608): B = 6300387154 (mod 9663676416), clock 30, endpoint 757754804 + 1162261467 z. -/
def route1237 : Chain :=
  ⟨⟨6300387154, 9663676416⟩, 30, [], 30⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6300387154 9663676416 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 5469166 (mod 8388608): B = 6300479314 (mod 9663676416), clock 30, endpoint 2273297663 + 3486784401 z. -/
def route1238 : Chain :=
  ⟨⟨6300479314, 9663676416⟩, 30, [], 30⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6300479314 9663676416 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 5469310 (mod 8388608): B = 6300645202 (mod 9663676416), clock 30, endpoint 2273357522 + 3486784401 z. -/
def route1239 : Chain :=
  ⟨⟨6300645202, 9663676416⟩, 30, [], 30⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6300645202 9663676416 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 5469519 (mod 8388608): B = 6300885970 (mod 9663676416), clock 30, endpoint 757814798 + 1162261467 z. -/
def route1240 : Chain :=
  ⟨⟨6300885970, 9663676416⟩, 30, [], 30⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6300885970 9663676416 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 5470207 (mod 8388608): B = 6301678546 (mod 9663676416), clock 30, endpoint 84212237 + 129140163 z. -/
def route1241 : Chain :=
  ⟨⟨6301678546, 9663676416⟩, 30, [], 30⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6301678546 9663676416 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 5470217 (mod 8388608): B = 6301690066 (mod 9663676416), clock 30, endpoint 84212390 + 129140163 z. -/
def route1242 : Chain :=
  ⟨⟨6301690066, 9663676416⟩, 30, [], 30⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6301690066 9663676416 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 5470758 (mod 8388608): B = 6302313298 (mod 9663676416), clock 30, endpoint 757986464 + 1162261467 z. -/
def route1243 : Chain :=
  ⟨⟨6302313298, 9663676416⟩, 30, [], 30⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6302313298 9663676416 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 5470977 (mod 8388608): B = 6302565586 (mod 9663676416), clock 30, endpoint 84224090 + 129140163 z. -/
def route1244 : Chain :=
  ⟨⟨6302565586, 9663676416⟩, 30, [], 30⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6302565586 9663676416 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 5471909 (mod 8388608): B = 6303639250 (mod 9663676416), clock 30, endpoint 28079480 + 43046721 z. -/
def route1245 : Chain :=
  ⟨⟨6303639250, 9663676416⟩, 30, [], 30⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6303639250 9663676416 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 5471911 (mod 8388608): B = 6303641554 (mod 9663676416), clock 30, endpoint 758146214 + 1162261467 z. -/
def route1246 : Chain :=
  ⟨⟨6303641554, 9663676416⟩, 30, [], 30⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6303641554 9663676416 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 5472103 (mod 8388608): B = 6303862738 (mod 9663676416), clock 30, endpoint 758172818 + 1162261467 z. -/
def route1247 : Chain :=
  ⟨⟨6303862738, 9663676416⟩, 30, [], 30⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6303862738 9663676416 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 5472215 (mod 8388608): B = 6303991762 (mod 9663676416), clock 30, endpoint 758188334 + 1162261467 z. -/
def route1248 : Chain :=
  ⟨⟨6303991762, 9663676416⟩, 30, [], 30⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6303991762 9663676416 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 5472497 (mod 8388608): B = 6304316626 (mod 9663676416), clock 30, endpoint 84247490 + 129140163 z. -/
def route1249 : Chain :=
  ⟨⟨6304316626, 9663676416⟩, 30, [], 30⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6304316626 9663676416 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 5472787 (mod 8388608): B = 6304650706 (mod 9663676416), clock 30, endpoint 758267588 + 1162261467 z. -/
def route1250 : Chain :=
  ⟨⟨6304650706, 9663676416⟩, 30, [], 30⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6304650706 9663676416 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 5473029 (mod 8388608): B = 6304929490 (mod 9663676416), clock 30, endpoint 84255680 + 129140163 z. -/
def route1251 : Chain :=
  ⟨⟨6304929490, 9663676416⟩, 30, [], 30⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6304929490 9663676416 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 5473198 (mod 8388608): B = 6305124178 (mod 9663676416), clock 30, endpoint 758324531 + 1162261467 z. -/
def route1252 : Chain :=
  ⟨⟨6305124178, 9663676416⟩, 30, [], 30⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6305124178 9663676416 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 5473312 (mod 8388608): B = 6305255506 (mod 9663676416), clock 30, endpoint 758340326 + 1162261467 z. -/
def route1253 : Chain :=
  ⟨⟨6305255506, 9663676416⟩, 30, [], 30⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6305255506 9663676416 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 5474093 (mod 8388608): B = 6306155218 (mod 9663676416), clock 30, endpoint 84272060 + 129140163 z. -/
def route1254 : Chain :=
  ⟨⟨6306155218, 9663676416⟩, 30, [], 30⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6306155218 9663676416 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 5474371 (mod 8388608): B = 6306475474 (mod 9663676416), clock 30, endpoint 758487053 + 1162261467 z. -/
def route1255 : Chain :=
  ⟨⟨6306475474, 9663676416⟩, 30, [], 30⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6306475474 9663676416 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 5474456 (mod 8388608): B = 6306573394 (mod 9663676416), clock 30, endpoint 2275496489 + 3486784401 z. -/
def route1256 : Chain :=
  ⟨⟨6306573394, 9663676416⟩, 30, [], 30⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6306573394 9663676416 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 5474959 (mod 8388608): B = 6307152850 (mod 9663676416), clock 30, endpoint 28095131 + 43046721 z. -/
def route1257 : Chain :=
  ⟨⟨6307152850, 9663676416⟩, 30, [], 30⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6307152850 9663676416 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 5475081 (mod 8388608): B = 6307293394 (mod 9663676416), clock 30, endpoint 84287270 + 129140163 z. -/
def route1258 : Chain :=
  ⟨⟨6307293394, 9663676416⟩, 30, [], 30⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6307293394 9663676416 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 5475284 (mod 8388608): B = 6307527250 (mod 9663676416), clock 30, endpoint 252871184 + 387420489 z. -/
def route1259 : Chain :=
  ⟨⟨6307527250, 9663676416⟩, 30, [], 30⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6307527250 9663676416 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 5475360 (mod 8388608): B = 6307614802 (mod 9663676416), clock 30, endpoint 252874694 + 387420489 z. -/
def route1260 : Chain :=
  ⟨⟨6307614802, 9663676416⟩, 30, [], 30⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6307614802 9663676416 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 5475626 (mod 8388608): B = 6307921234 (mod 9663676416), clock 30, endpoint 252886979 + 387420489 z. -/
def route1261 : Chain :=
  ⟨⟨6307921234, 9663676416⟩, 30, [], 30⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6307921234 9663676416 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 5475630 (mod 8388608): B = 6307925842 (mod 9663676416), clock 30, endpoint 758661491 + 1162261467 z. -/
def route1262 : Chain :=
  ⟨⟨6307925842, 9663676416⟩, 30, [], 30⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6307925842 9663676416 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 5475803 (mod 8388608): B = 6308125138 (mod 9663676416), clock 30, endpoint 84298385 + 129140163 z. -/
def route1263 : Chain :=
  ⟨⟨6308125138, 9663676416⟩, 30, [], 30⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6308125138 9663676416 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 5476082 (mod 8388608): B = 6308446546 (mod 9663676416), clock 30, endpoint 252908039 + 387420489 z. -/
def route1264 : Chain :=
  ⟨⟨6308446546, 9663676416⟩, 30, [], 30⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6308446546 9663676416 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 5476104 (mod 8388608): B = 6308471890 (mod 9663676416), clock 30, endpoint 758727164 + 1162261467 z. -/
def route1265 : Chain :=
  ⟨⟨6308471890, 9663676416⟩, 30, [], 30⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6308471890 9663676416 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 5476276 (mod 8388608): B = 6308670034 (mod 9663676416), clock 30, endpoint 758750996 + 1162261467 z. -/
def route1266 : Chain :=
  ⟨⟨6308670034, 9663676416⟩, 30, [], 30⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6308670034 9663676416 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 5476308 (mod 8388608): B = 6308706898 (mod 9663676416), clock 30, endpoint 2276266286 + 3486784401 z. -/
def route1267 : Chain :=
  ⟨⟨6308706898, 9663676416⟩, 30, [], 30⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6308706898 9663676416 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 5476373 (mod 8388608): B = 6308781778 (mod 9663676416), clock 30, endpoint 84307160 + 129140163 z. -/
def route1268 : Chain :=
  ⟨⟨6308781778, 9663676416⟩, 30, [], 30⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6308781778 9663676416 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 5476831 (mod 8388608): B = 6309309394 (mod 9663676416), clock 30, endpoint 758827892 + 1162261467 z. -/
def route1269 : Chain :=
  ⟨⟨6309309394, 9663676416⟩, 30, [], 30⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6309309394 9663676416 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 5476943 (mod 8388608): B = 6309438418 (mod 9663676416), clock 30, endpoint 84315935 + 129140163 z. -/
def route1270 : Chain :=
  ⟨⟨6309438418, 9663676416⟩, 30, [], 30⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6309438418 9663676416 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 5477112 (mod 8388608): B = 6309633106 (mod 9663676416), clock 30, endpoint 758866826 + 1162261467 z. -/
def route1271 : Chain :=
  ⟨⟨6309633106, 9663676416⟩, 30, [], 30⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6309633106 9663676416 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 5477215 (mod 8388608): B = 6309751762 (mod 9663676416), clock 30, endpoint 2276643287 + 3486784401 z. -/
def route1272 : Chain :=
  ⟨⟨6309751762, 9663676416⟩, 30, [], 30⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6309751762 9663676416 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 5477287 (mod 8388608): B = 6309834706 (mod 9663676416), clock 30, endpoint 758891072 + 1162261467 z. -/
def route1273 : Chain :=
  ⟨⟨6309834706, 9663676416⟩, 30, [], 30⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6309834706 9663676416 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 5477336 (mod 8388608): B = 6309891154 (mod 9663676416), clock 30, endpoint 252965954 + 387420489 z. -/
def route1274 : Chain :=
  ⟨⟨6309891154, 9663676416⟩, 30, [], 30⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6309891154 9663676416 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 5478248 (mod 8388608): B = 6310941778 (mod 9663676416), clock 30, endpoint 253008074 + 387420489 z. -/
def route1275 : Chain :=
  ⟨⟨6310941778, 9663676416⟩, 30, [], 30⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6310941778 9663676416 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 5478384 (mod 8388608): B = 6311098450 (mod 9663676416), clock 30, endpoint 759043064 + 1162261467 z. -/
def route1276 : Chain :=
  ⟨⟨6311098450, 9663676416⟩, 30, [], 30⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6311098450 9663676416 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 5479085 (mod 8388608): B = 6311906002 (mod 9663676416), clock 30, endpoint 84348911 + 129140163 z. -/
def route1277 : Chain :=
  ⟨⟨6311906002, 9663676416⟩, 30, [], 30⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6311906002 9663676416 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 5479466 (mod 8388608): B = 6312344914 (mod 9663676416), clock 30, endpoint 759192977 + 1162261467 z. -/
def route1278 : Chain :=
  ⟨⟨6312344914, 9663676416⟩, 30, [], 30⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6312344914 9663676416 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 5479476 (mod 8388608): B = 6312356434 (mod 9663676416), clock 30, endpoint 759194363 + 1162261467 z. -/
def route1279 : Chain :=
  ⟨⟨6312356434, 9663676416⟩, 30, [], 30⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6312356434 9663676416 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 5479672 (mod 8388608): B = 6312582226 (mod 9663676416), clock 30, endpoint 84357947 + 129140163 z. -/
def route1280 : Chain :=
  ⟨⟨6312582226, 9663676416⟩, 30, [], 30⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6312582226 9663676416 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 5479922 (mod 8388608): B = 6312870226 (mod 9663676416), clock 30, endpoint 759256157 + 1162261467 z. -/
def route1281 : Chain :=
  ⟨⟨6312870226, 9663676416⟩, 30, [], 30⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6312870226 9663676416 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 5480774 (mod 8388608): B = 6313851730 (mod 9663676416), clock 30, endpoint 84374912 + 129140163 z. -/
def route1282 : Chain :=
  ⟨⟨6313851730, 9663676416⟩, 30, [], 30⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6313851730 9663676416 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 5481268 (mod 8388608): B = 6314420818 (mod 9663676416), clock 30, endpoint 84382517 + 129140163 z. -/
def route1283 : Chain :=
  ⟨⟨6314420818, 9663676416⟩, 30, [], 30⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6314420818 9663676416 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 5481336 (mod 8388608): B = 6314499154 (mod 9663676416), clock 30, endpoint 28127855 + 43046721 z. -/
def route1284 : Chain :=
  ⟨⟨6314499154, 9663676416⟩, 30, [], 30⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6314499154 9663676416 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 5481504 (mod 8388608): B = 6314692690 (mod 9663676416), clock 30, endpoint 2278426040 + 3486784401 z. -/
def route1285 : Chain :=
  ⟨⟨6314692690, 9663676416⟩, 30, [], 30⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6314692690 9663676416 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 5482078 (mod 8388608): B = 6315353938 (mod 9663676416), clock 30, endpoint 253184960 + 387420489 z. -/
def route1286 : Chain :=
  ⟨⟨6315353938, 9663676416⟩, 30, [], 30⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6315353938 9663676416 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 5482583 (mod 8388608): B = 6315935698 (mod 9663676416), clock 30, endpoint 28134254 + 43046721 z. -/
def route1287 : Chain :=
  ⟨⟨6315935698, 9663676416⟩, 30, [], 30⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6315935698 9663676416 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 5483153 (mod 8388608): B = 6316592338 (mod 9663676416), clock 30, endpoint 28137179 + 43046721 z. -/
def route1288 : Chain :=
  ⟨⟨6316592338, 9663676416⟩, 30, [], 30⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6316592338 9663676416 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 5483503 (mod 8388608): B = 6316995538 (mod 9663676416), clock 30, endpoint 759752318 + 1162261467 z. -/
def route1289 : Chain :=
  ⟨⟨6316995538, 9663676416⟩, 30, [], 30⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6316995538 9663676416 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 5483713 (mod 8388608): B = 6317237458 (mod 9663676416), clock 30, endpoint 253260470 + 387420489 z. -/
def route1290 : Chain :=
  ⟨⟨6317237458, 9663676416⟩, 30, [], 30⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6317237458 9663676416 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 5483795 (mod 8388608): B = 6317331922 (mod 9663676416), clock 30, endpoint 253264259 + 387420489 z. -/
def route1291 : Chain :=
  ⟨⟨6317331922, 9663676416⟩, 30, [], 30⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6317331922 9663676416 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 5483897 (mod 8388608): B = 6317449426 (mod 9663676416), clock 30, endpoint 9380333 + 14348907 z. -/
def route1292 : Chain :=
  ⟨⟨6317449426, 9663676416⟩, 30, [], 30⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6317449426 9663676416 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 5483968 (mod 8388608): B = 6317531218 (mod 9663676416), clock 30, endpoint 759816740 + 1162261467 z. -/
def route1293 : Chain :=
  ⟨⟨6317531218, 9663676416⟩, 30, [], 30⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6317531218 9663676416 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 5483971 (mod 8388608): B = 6317534674 (mod 9663676416), clock 30, endpoint 253272386 + 387420489 z. -/
def route1294 : Chain :=
  ⟨⟨6317534674, 9663676416⟩, 30, [], 30⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6317534674 9663676416 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 5484082 (mod 8388608): B = 6317662546 (mod 9663676416), clock 30, endpoint 759832535 + 1162261467 z. -/
def route1295 : Chain :=
  ⟨⟨6317662546, 9663676416⟩, 30, [], 30⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6317662546 9663676416 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 5484846 (mod 8388608): B = 6318542674 (mod 9663676416), clock 30, endpoint 2279815166 + 3486784401 z. -/
def route1296 : Chain :=
  ⟨⟨6318542674, 9663676416⟩, 30, [], 30⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6318542674 9663676416 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 5484967 (mod 8388608): B = 6318682066 (mod 9663676416), clock 30, endpoint 253318385 + 387420489 z. -/
def route1297 : Chain :=
  ⟨⟨6318682066, 9663676416⟩, 30, [], 30⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6318682066 9663676416 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 5484997 (mod 8388608): B = 6318716626 (mod 9663676416), clock 30, endpoint 253319771 + 387420489 z. -/
def route1298 : Chain :=
  ⟨⟨6318716626, 9663676416⟩, 30, [], 30⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6318716626 9663676416 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 5485111 (mod 8388608): B = 6318847954 (mod 9663676416), clock 30, endpoint 253325036 + 387420489 z. -/
def route1299 : Chain :=
  ⟨⟨6318847954, 9663676416⟩, 30, [], 30⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6318847954 9663676416 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 5485112 (mod 8388608): B = 6318849106 (mod 9663676416), clock 30, endpoint 2279925731 + 3486784401 z. -/
def route1300 : Chain :=
  ⟨⟨6318849106, 9663676416⟩, 30, [], 30⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6318849106 9663676416 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 5485157 (mod 8388608): B = 6318900946 (mod 9663676416), clock 30, endpoint 253327160 + 387420489 z. -/
def route1301 : Chain :=
  ⟨⟨6318900946, 9663676416⟩, 30, [], 30⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6318900946 9663676416 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 5486398 (mod 8388608): B = 6320330578 (mod 9663676416), clock 30, endpoint 84461492 + 129140163 z. -/
def route1302 : Chain :=
  ⟨⟨6320330578, 9663676416⟩, 30, [], 30⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6320330578 9663676416 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 5487099 (mod 8388608): B = 6321138130 (mod 9663676416), clock 30, endpoint 760250549 + 1162261467 z. -/
def route1303 : Chain :=
  ⟨⟨6321138130, 9663676416⟩, 30, [], 30⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6321138130 9663676416 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 5487678 (mod 8388608): B = 6321805138 (mod 9663676416), clock 30, endpoint 253443593 + 387420489 z. -/
def route1304 : Chain :=
  ⟨⟨6321805138, 9663676416⟩, 30, [], 30⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6321805138 9663676416 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 5487721 (mod 8388608): B = 6321854674 (mod 9663676416), clock 30, endpoint 84481859 + 129140163 z. -/
def route1305 : Chain :=
  ⟨⟨6321854674, 9663676416⟩, 30, [], 30⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6321854674 9663676416 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 5487885 (mod 8388608): B = 6322043602 (mod 9663676416), clock 30, endpoint 253453151 + 387420489 z. -/
def route1306 : Chain :=
  ⟨⟨6322043602, 9663676416⟩, 30, [], 30⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6322043602 9663676416 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 5487941 (mod 8388608): B = 6322108114 (mod 9663676416), clock 30, endpoint 28161749 + 43046721 z. -/
def route1307 : Chain :=
  ⟨⟨6322108114, 9663676416⟩, 30, [], 30⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6322108114 9663676416 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 5488391 (mod 8388608): B = 6322626514 (mod 9663676416), clock 30, endpoint 760429559 + 1162261467 z. -/
def route1308 : Chain :=
  ⟨⟨6322626514, 9663676416⟩, 30, [], 30⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6322626514 9663676416 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 5489434 (mod 8388608): B = 6323828050 (mod 9663676416), clock 30, endpoint 2281722200 + 3486784401 z. -/
def route1309 : Chain :=
  ⟨⟨6323828050, 9663676416⟩, 30, [], 30⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6323828050 9663676416 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 5489856 (mod 8388608): B = 6324314194 (mod 9663676416), clock 30, endpoint 760632536 + 1162261467 z. -/
def route1310 : Chain :=
  ⟨⟨6324314194, 9663676416⟩, 30, [], 30⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6324314194 9663676416 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 5489923 (mod 8388608): B = 6324391378 (mod 9663676416), clock 30, endpoint 2281925459 + 3486784401 z. -/
def route1311 : Chain :=
  ⟨⟨6324391378, 9663676416⟩, 30, [], 30⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6324391378 9663676416 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 5490258 (mod 8388608): B = 6324777298 (mod 9663676416), clock 30, endpoint 760688234 + 1162261467 z. -/
def route1312 : Chain :=
  ⟨⟨6324777298, 9663676416⟩, 30, [], 30⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6324777298 9663676416 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 5490804 (mod 8388608): B = 6325406290 (mod 9663676416), clock 30, endpoint 253587962 + 387420489 z. -/
def route1313 : Chain :=
  ⟨⟨6325406290, 9663676416⟩, 30, [], 30⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6325406290 9663676416 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 5491208 (mod 8388608): B = 6325871698 (mod 9663676416), clock 30, endpoint 760819859 + 1162261467 z. -/
def route1314 : Chain :=
  ⟨⟨6325871698, 9663676416⟩, 30, [], 30⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6325871698 9663676416 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 5491255 (mod 8388608): B = 6325925842 (mod 9663676416), clock 30, endpoint 84536264 + 129140163 z. -/
def route1315 : Chain :=
  ⟨⟨6325925842, 9663676416⟩, 30, [], 30⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6325925842 9663676416 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 5491519 (mod 8388608): B = 6326229970 (mod 9663676416), clock 30, endpoint 2282588849 + 3486784401 z. -/
def route1316 : Chain :=
  ⟨⟨6326229970, 9663676416⟩, 30, [], 30⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6326229970 9663676416 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 5491800 (mod 8388608): B = 6326553682 (mod 9663676416), clock 30, endpoint 253633961 + 387420489 z. -/
def route1317 : Chain :=
  ⟨⟨6326553682, 9663676416⟩, 30, [], 30⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6326553682 9663676416 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 5491832 (mod 8388608): B = 6326590546 (mod 9663676416), clock 30, endpoint 84545147 + 129140163 z. -/
def route1318 : Chain :=
  ⟨⟨6326590546, 9663676416⟩, 30, [], 30⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6326590546 9663676416 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 5491912 (mod 8388608): B = 6326682706 (mod 9663676416), clock 30, endpoint 2282752199 + 3486784401 z. -/
def route1319 : Chain :=
  ⟨⟨6326682706, 9663676416⟩, 30, [], 30⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6326682706 9663676416 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 5491914 (mod 8388608): B = 6326685010 (mod 9663676416), clock 30, endpoint 253639226 + 387420489 z. -/
def route1320 : Chain :=
  ⟨⟨6326685010, 9663676416⟩, 30, [], 30⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6326685010 9663676416 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 5492103 (mod 8388608): B = 6326902738 (mod 9663676416), clock 30, endpoint 253647956 + 387420489 z. -/
def route1321 : Chain :=
  ⟨⟨6326902738, 9663676416⟩, 30, [], 30⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6326902738 9663676416 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 5492195 (mod 8388608): B = 6327008722 (mod 9663676416), clock 30, endpoint 84550736 + 129140163 z. -/
def route1322 : Chain :=
  ⟨⟨6327008722, 9663676416⟩, 30, [], 30⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6327008722 9663676416 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 5492382 (mod 8388608): B = 6327224146 (mod 9663676416), clock 30, endpoint 6848842673 + 10460353203 z. -/
def route1323 : Chain :=
  ⟨⟨6327224146, 9663676416⟩, 30, [], 30⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6327224146 9663676416 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 5492559 (mod 8388608): B = 6327428050 (mod 9663676416), clock 30, endpoint 253669016 + 387420489 z. -/
def route1324 : Chain :=
  ⟨⟨6327428050, 9663676416⟩, 30, [], 30⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6327428050 9663676416 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 5493582 (mod 8388608): B = 6328606546 (mod 9663676416), clock 30, endpoint 761148782 + 1162261467 z. -/
def route1325 : Chain :=
  ⟨⟨6328606546, 9663676416⟩, 30, [], 30⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6328606546 9663676416 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 5493677 (mod 8388608): B = 6328715986 (mod 9663676416), clock 30, endpoint 253720649 + 387420489 z. -/
def route1326 : Chain :=
  ⟨⟨6328715986, 9663676416⟩, 30, [], 30⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6328715986 9663676416 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 5494080 (mod 8388608): B = 6329180242 (mod 9663676416), clock 30, endpoint 253739261 + 387420489 z. -/
def route1327 : Chain :=
  ⟨⟨6329180242, 9663676416⟩, 30, [], 30⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6329180242 9663676416 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 5494367 (mod 8388608): B = 6329510866 (mod 9663676416), clock 30, endpoint 2283772637 + 3486784401 z. -/
def route1328 : Chain :=
  ⟨⟨6329510866, 9663676416⟩, 30, [], 30⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6329510866 9663676416 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 5495110 (mod 8388608): B = 6330366802 (mod 9663676416), clock 30, endpoint 761360492 + 1162261467 z. -/
def route1329 : Chain :=
  ⟨⟨6330366802, 9663676416⟩, 30, [], 30⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6330366802 9663676416 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 5495238 (mod 8388608): B = 6330514258 (mod 9663676416), clock 30, endpoint 84597581 + 129140163 z. -/
def route1330 : Chain :=
  ⟨⟨6330514258, 9663676416⟩, 30, [], 30⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6330514258 9663676416 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 5495754 (mod 8388608): B = 6331108690 (mod 9663676416), clock 30, endpoint 761449718 + 1162261467 z. -/
def route1331 : Chain :=
  ⟨⟨6331108690, 9663676416⟩, 30, [], 30⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6331108690 9663676416 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 5495882 (mod 8388608): B = 6331256146 (mod 9663676416), clock 30, endpoint 2284402358 + 3486784401 z. -/
def route1332 : Chain :=
  ⟨⟨6331256146, 9663676416⟩, 30, [], 30⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6331256146 9663676416 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 5496072 (mod 8388608): B = 6331475026 (mod 9663676416), clock 30, endpoint 2284481333 + 3486784401 z. -/
def route1333 : Chain :=
  ⟨⟨6331475026, 9663676416⟩, 30, [], 30⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6331475026 9663676416 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 5496074 (mod 8388608): B = 6331477330 (mod 9663676416), clock 30, endpoint 84610451 + 129140163 z. -/
def route1334 : Chain :=
  ⟨⟨6331477330, 9663676416⟩, 30, [], 30⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6331477330 9663676416 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 5496243 (mod 8388608): B = 6331672018 (mod 9663676416), clock 30, endpoint 6853657232 + 10460353203 z. -/
def route1335 : Chain :=
  ⟨⟨6331672018, 9663676416⟩, 30, [], 30⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6331672018 9663676416 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 5497517 (mod 8388608): B = 6333139666 (mod 9663676416), clock 30, endpoint 28210889 + 43046721 z. -/
def route1336 : Chain :=
  ⟨⟨6333139666, 9663676416⟩, 30, [], 30⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6333139666 9663676416 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 5497626 (mod 8388608): B = 6333265234 (mod 9663676416), clock 30, endpoint 2285127263 + 3486784401 z. -/
def route1337 : Chain :=
  ⟨⟨6333265234, 9663676416⟩, 30, [], 30⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6333265234 9663676416 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 5497837 (mod 8388608): B = 6333508306 (mod 9663676416), clock 30, endpoint 84637592 + 129140163 z. -/
def route1338 : Chain :=
  ⟨⟨6333508306, 9663676416⟩, 30, [], 30⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6333508306 9663676416 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 5497858 (mod 8388608): B = 6333532498 (mod 9663676416), clock 30, endpoint 2285223698 + 3486784401 z. -/
def route1339 : Chain :=
  ⟨⟨6333532498, 9663676416⟩, 30, [], 30⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6333532498 9663676416 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 5498351 (mod 8388608): B = 6334100434 (mod 9663676416), clock 30, endpoint 84645506 + 129140163 z. -/
def route1340 : Chain :=
  ⟨⟨6334100434, 9663676416⟩, 30, [], 30⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6334100434 9663676416 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 5498619 (mod 8388608): B = 6334409170 (mod 9663676416), clock 30, endpoint 9405515 + 14348907 z. -/
def route1341 : Chain :=
  ⟨⟨6334409170, 9663676416⟩, 30, [], 30⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6334409170 9663676416 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 5499539 (mod 8388608): B = 6335469010 (mod 9663676416), clock 30, endpoint 761974139 + 1162261467 z. -/
def route1342 : Chain :=
  ⟨⟨6335469010, 9663676416⟩, 30, [], 30⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6335469010 9663676416 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 5499800 (mod 8388608): B = 6335769682 (mod 9663676416), clock 30, endpoint 762010301 + 1162261467 z. -/
def route1343 : Chain :=
  ⟨⟨6335769682, 9663676416⟩, 30, [], 30⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6335769682 9663676416 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 5500370 (mod 8388608): B = 6336426322 (mod 9663676416), clock 30, endpoint 762089276 + 1162261467 z. -/
def route1344 : Chain :=
  ⟨⟨6336426322, 9663676416⟩, 30, [], 30⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6336426322 9663676416 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 5500408 (mod 8388608): B = 6336470098 (mod 9663676416), clock 30, endpoint 762094541 + 1162261467 z. -/
def route1345 : Chain :=
  ⟨⟨6336470098, 9663676416⟩, 30, [], 30⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6336470098 9663676416 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 5500674 (mod 8388608): B = 6336776530 (mod 9663676416), clock 30, endpoint 762131396 + 1162261467 z. -/
def route1346 : Chain :=
  ⟨⟨6336776530, 9663676416⟩, 30, [], 30⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6336776530 9663676416 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 5500761 (mod 8388608): B = 6336876754 (mod 9663676416), clock 30, endpoint 254047817 + 387420489 z. -/
def route1347 : Chain :=
  ⟨⟨6336876754, 9663676416⟩, 30, [], 30⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6336876754 9663676416 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 5500837 (mod 8388608): B = 6336964306 (mod 9663676416), clock 30, endpoint 254051327 + 387420489 z. -/
def route1348 : Chain :=
  ⟨⟨6336964306, 9663676416⟩, 30, [], 30⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6336964306 9663676416 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 5500879 (mod 8388608): B = 6337012690 (mod 9663676416), clock 30, endpoint 762159800 + 1162261467 z. -/
def route1349 : Chain :=
  ⟨⟨6337012690, 9663676416⟩, 30, [], 30⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6337012690 9663676416 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 5501031 (mod 8388608): B = 6337187794 (mod 9663676416), clock 30, endpoint 762180860 + 1162261467 z. -/
def route1350 : Chain :=
  ⟨⟨6337187794, 9663676416⟩, 30, [], 30⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6337187794 9663676416 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 5501037 (mod 8388608): B = 6337194706 (mod 9663676416), clock 30, endpoint 28228952 + 43046721 z. -/
def route1351 : Chain :=
  ⟨⟨6337194706, 9663676416⟩, 30, [], 30⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6337194706 9663676416 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 5501183 (mod 8388608): B = 6337362898 (mod 9663676416), clock 30, endpoint 762201920 + 1162261467 z. -/
def route1352 : Chain :=
  ⟨⟨6337362898, 9663676416⟩, 30, [], 30⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6337362898 9663676416 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 5501787 (mod 8388608): B = 6338058706 (mod 9663676416), clock 30, endpoint 254095202 + 387420489 z. -/
def route1353 : Chain :=
  ⟨⟨6338058706, 9663676416⟩, 30, [], 30⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6338058706 9663676416 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 5501829 (mod 8388608): B = 6338107090 (mod 9663676416), clock 30, endpoint 6860622827 + 10460353203 z. -/
def route1354 : Chain :=
  ⟨⟨6338107090, 9663676416⟩, 30, [], 30⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6338107090 9663676416 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 5501866 (mod 8388608): B = 6338149714 (mod 9663676416), clock 30, endpoint 2286889649 + 3486784401 z. -/
def route1355 : Chain :=
  ⟨⟨6338149714, 9663676416⟩, 30, [], 30⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6338149714 9663676416 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 5502199 (mod 8388608): B = 6338533330 (mod 9663676416), clock 30, endpoint 84704744 + 129140163 z. -/
def route1356 : Chain :=
  ⟨⟨6338533330, 9663676416⟩, 30, [], 30⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6338533330 9663676416 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 5502513 (mod 8388608): B = 6338895058 (mod 9663676416), clock 30, endpoint 762386195 + 1162261467 z. -/
def route1357 : Chain :=
  ⟨⟨6338895058, 9663676416⟩, 30, [], 30⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6338895058 9663676416 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 5503223 (mod 8388608): B = 6339712978 (mod 9663676416), clock 30, endpoint 254161523 + 387420489 z. -/
def route1358 : Chain :=
  ⟨⟨6339712978, 9663676416⟩, 30, [], 30⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6339712978 9663676416 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 5503646 (mod 8388608): B = 6340200274 (mod 9663676416), clock 30, endpoint 6862888559 + 10460353203 z. -/
def route1359 : Chain :=
  ⟨⟨6340200274, 9663676416⟩, 30, [], 30⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6340200274 9663676416 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 5503767 (mod 8388608): B = 6340339666 (mod 9663676416), clock 30, endpoint 762559940 + 1162261467 z. -/
def route1360 : Chain :=
  ⟨⟨6340339666, 9663676416⟩, 30, [], 30⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6340339666 9663676416 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 5504351 (mod 8388608): B = 6341012434 (mod 9663676416), clock 30, endpoint 84737873 + 129140163 z. -/
def route1361 : Chain :=
  ⟨⟨6341012434, 9663676416⟩, 30, [], 30⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6341012434 9663676416 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 5504451 (mod 8388608): B = 6341127634 (mod 9663676416), clock 30, endpoint 762654710 + 1162261467 z. -/
def route1362 : Chain :=
  ⟨⟨6341127634, 9663676416⟩, 30, [], 30⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6341127634 9663676416 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 5504857 (mod 8388608): B = 6341595346 (mod 9663676416), clock 30, endpoint 254236988 + 387420489 z. -/
def route1363 : Chain :=
  ⟨⟨6341595346, 9663676416⟩, 30, [], 30⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6341595346 9663676416 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 5504949 (mod 8388608): B = 6341701330 (mod 9663676416), clock 30, endpoint 254241236 + 387420489 z. -/
def route1364 : Chain :=
  ⟨⟨6341701330, 9663676416⟩, 30, [], 30⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6341701330 9663676416 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 5505477 (mod 8388608): B = 6342309586 (mod 9663676416), clock 30, endpoint 762796865 + 1162261467 z. -/
def route1365 : Chain :=
  ⟨⟨6342309586, 9663676416⟩, 30, [], 30⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6342309586 9663676416 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 5505619 (mod 8388608): B = 6342473170 (mod 9663676416), clock 30, endpoint 84757394 + 129140163 z. -/
def route1366 : Chain :=
  ⟨⟨6342473170, 9663676416⟩, 30, [], 30⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6342473170 9663676416 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 5505871 (mod 8388608): B = 6342763474 (mod 9663676416), clock 30, endpoint 84761273 + 129140163 z. -/
def route1367 : Chain :=
  ⟨⟨6342763474, 9663676416⟩, 30, [], 30⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6342763474 9663676416 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 5505897 (mod 8388608): B = 6342793426 (mod 9663676416), clock 30, endpoint 2288565164 + 3486784401 z. -/
def route1368 : Chain :=
  ⟨⟨6342793426, 9663676416⟩, 30, [], 30⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6342793426 9663676416 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 5506090 (mod 8388608): B = 6343015762 (mod 9663676416), clock 30, endpoint 762881795 + 1162261467 z. -/
def route1369 : Chain :=
  ⟨⟨6343015762, 9663676416⟩, 30, [], 30⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6343015762 9663676416 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 5506097 (mod 8388608): B = 6343023826 (mod 9663676416), clock 30, endpoint 2288648297 + 3486784401 z. -/
def route1370 : Chain :=
  ⟨⟨6343023826, 9663676416⟩, 30, [], 30⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6343023826 9663676416 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 5506573 (mod 8388608): B = 6343572178 (mod 9663676416), clock 30, endpoint 254316239 + 387420489 z. -/
def route1371 : Chain :=
  ⟨⟨6343572178, 9663676416⟩, 30, [], 30⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6343572178 9663676416 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 5506766 (mod 8388608): B = 6343794514 (mod 9663676416), clock 30, endpoint 2288926370 + 3486784401 z. -/
def route1372 : Chain :=
  ⟨⟨6343794514, 9663676416⟩, 30, [], 30⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6343794514 9663676416 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 5506774 (mod 8388608): B = 6343803730 (mod 9663676416), clock 30, endpoint 762976565 + 1162261467 z. -/
def route1373 : Chain :=
  ⟨⟨6343803730, 9663676416⟩, 30, [], 30⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6343803730 9663676416 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 5507023 (mod 8388608): B = 6344090578 (mod 9663676416), clock 30, endpoint 254337023 + 387420489 z. -/
def route1374 : Chain :=
  ⟨⟨6344090578, 9663676416⟩, 30, [], 30⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6344090578 9663676416 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 5507138 (mod 8388608): B = 6344223058 (mod 9663676416), clock 30, endpoint 254342333 + 387420489 z. -/
def route1375 : Chain :=
  ⟨⟨6344223058, 9663676416⟩, 30, [], 30⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6344223058 9663676416 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 5507320 (mod 8388608): B = 6344432722 (mod 9663676416), clock 30, endpoint 254350739 + 387420489 z. -/
def route1376 : Chain :=
  ⟨⟨6344432722, 9663676416⟩, 30, [], 30⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6344432722 9663676416 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 5507366 (mod 8388608): B = 6344485714 (mod 9663676416), clock 30, endpoint 254352863 + 387420489 z. -/
def route1377 : Chain :=
  ⟨⟨6344485714, 9663676416⟩, 30, [], 30⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6344485714 9663676416 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 5508696 (mod 8388608): B = 6346017874 (mod 9663676416), clock 30, endpoint 254414288 + 387420489 z. -/
def route1378 : Chain :=
  ⟨⟨6346017874, 9663676416⟩, 30, [], 30⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6346017874 9663676416 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 5508853 (mod 8388608): B = 6346198738 (mod 9663676416), clock 30, endpoint 84807182 + 129140163 z. -/
def route1379 : Chain :=
  ⟨⟨6346198738, 9663676416⟩, 30, [], 30⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6346198738 9663676416 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 5508987 (mod 8388608): B = 6346353106 (mod 9663676416), clock 30, endpoint 28269749 + 43046721 z. -/
def route1380 : Chain :=
  ⟨⟨6346353106, 9663676416⟩, 30, [], 30⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6346353106 9663676416 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 5509266 (mod 8388608): B = 6346674514 (mod 9663676416), clock 30, endpoint 254440613 + 387420489 z. -/
def route1381 : Chain :=
  ⟨⟨6346674514, 9663676416⟩, 30, [], 30⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6346674514 9663676416 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 5509815 (mod 8388608): B = 6347306962 (mod 9663676416), clock 30, endpoint 763397903 + 1162261467 z. -/
def route1382 : Chain :=
  ⟨⟨6347306962, 9663676416⟩, 30, [], 30⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6347306962 9663676416 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 5510120 (mod 8388608): B = 6347658322 (mod 9663676416), clock 30, endpoint 84826685 + 129140163 z. -/
def route1383 : Chain :=
  ⟨⟨6347658322, 9663676416⟩, 30, [], 30⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6347658322 9663676416 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 5510323 (mod 8388608): B = 6347892178 (mod 9663676416), clock 30, endpoint 2290404863 + 3486784401 z. -/
def route1384 : Chain :=
  ⟨⟨6347892178, 9663676416⟩, 30, [], 30⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6347892178 9663676416 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 5510575 (mod 8388608): B = 6348182482 (mod 9663676416), clock 30, endpoint 763503203 + 1162261467 z. -/
def route1385 : Chain :=
  ⟨⟨6348182482, 9663676416⟩, 30, [], 30⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6348182482 9663676416 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 5510803 (mod 8388608): B = 6348445138 (mod 9663676416), clock 30, endpoint 763534793 + 1162261467 z. -/
def route1386 : Chain :=
  ⟨⟨6348445138, 9663676416⟩, 30, [], 30⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6348445138 9663676416 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 5510826 (mod 8388608): B = 6348471634 (mod 9663676416), clock 30, endpoint 763537979 + 1162261467 z. -/
def route1387 : Chain :=
  ⟨⟨6348471634, 9663676416⟩, 30, [], 30⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6348471634 9663676416 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 5510912 (mod 8388608): B = 6348570706 (mod 9663676416), clock 30, endpoint 763549895 + 1162261467 z. -/
def route1388 : Chain :=
  ⟨⟨6348570706, 9663676416⟩, 30, [], 30⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6348570706 9663676416 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 5510994 (mod 8388608): B = 6348665170 (mod 9663676416), clock 30, endpoint 84840140 + 129140163 z. -/
def route1389 : Chain :=
  ⟨⟨6348665170, 9663676416⟩, 30, [], 30⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6348665170 9663676416 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 5511170 (mod 8388608): B = 6348867922 (mod 9663676416), clock 30, endpoint 763585643 + 1162261467 z. -/
def route1390 : Chain :=
  ⟨⟨6348867922, 9663676416⟩, 30, [], 30⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6348867922 9663676416 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 5511222 (mod 8388608): B = 6348927826 (mod 9663676416), clock 30, endpoint 84843650 + 129140163 z. -/
def route1391 : Chain :=
  ⟨⟨6348927826, 9663676416⟩, 30, [], 30⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6348927826 9663676416 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 5511320 (mod 8388608): B = 6349040722 (mod 9663676416), clock 30, endpoint 763606424 + 1162261467 z. -/
def route1392 : Chain :=
  ⟨⟨6349040722, 9663676416⟩, 30, [], 30⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6349040722 9663676416 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 5511866 (mod 8388608): B = 6349669714 (mod 9663676416), clock 30, endpoint 2291046221 + 3486784401 z. -/
def route1393 : Chain :=
  ⟨⟨6349669714, 9663676416⟩, 30, [], 30⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6349669714 9663676416 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 5512215 (mod 8388608): B = 6350071762 (mod 9663676416), clock 30, endpoint 254576810 + 387420489 z. -/
def route1394 : Chain :=
  ⟨⟨6350071762, 9663676416⟩, 30, [], 30⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6350071762 9663676416 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 5512322 (mod 8388608): B = 6350195026 (mod 9663676416), clock 30, endpoint 2291235761 + 3486784401 z. -/
def route1395 : Chain :=
  ⟨⟨6350195026, 9663676416⟩, 30, [], 30⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6350195026 9663676416 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 5512398 (mod 8388608): B = 6350282578 (mod 9663676416), clock 30, endpoint 2291267351 + 3486784401 z. -/
def route1396 : Chain :=
  ⟨⟨6350282578, 9663676416⟩, 30, [], 30⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6350282578 9663676416 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 5512920 (mod 8388608): B = 6350883922 (mod 9663676416), clock 30, endpoint 2291484323 + 3486784401 z. -/
def route1397 : Chain :=
  ⟨⟨6350883922, 9663676416⟩, 30, [], 30⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6350883922 9663676416 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 5512944 (mod 8388608): B = 6350911570 (mod 9663676416), clock 30, endpoint 254610479 + 387420489 z. -/
def route1398 : Chain :=
  ⟨⟨6350911570, 9663676416⟩, 30, [], 30⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6350911570 9663676416 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 5512965 (mod 8388608): B = 6350935762 (mod 9663676416), clock 30, endpoint 254611451 + 387420489 z. -/
def route1399 : Chain :=
  ⟨⟨6350935762, 9663676416⟩, 30, [], 30⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6350935762 9663676416 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 5513022 (mod 8388608): B = 6351001426 (mod 9663676416), clock 30, endpoint 84871361 + 129140163 z. -/
def route1400 : Chain :=
  ⟨⟨6351001426, 9663676416⟩, 30, [], 30⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6351001426 9663676416 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 5513083 (mod 8388608): B = 6351071698 (mod 9663676416), clock 30, endpoint 9430256 + 14348907 z. -/
def route1401 : Chain :=
  ⟨⟨6351071698, 9663676416⟩, 30, [], 30⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6351071698 9663676416 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 5513221 (mod 8388608): B = 6351230674 (mod 9663676416), clock 30, endpoint 28291475 + 43046721 z. -/
def route1402 : Chain :=
  ⟨⟨6351230674, 9663676416⟩, 30, [], 30⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6351230674 9663676416 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 5513464 (mod 8388608): B = 6351510610 (mod 9663676416), clock 30, endpoint 84878165 + 129140163 z. -/
def route1403 : Chain :=
  ⟨⟨6351510610, 9663676416⟩, 30, [], 30⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6351510610 9663676416 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 5513894 (mod 8388608): B = 6352005970 (mod 9663676416), clock 30, endpoint 763963058 + 1162261467 z. -/
def route1404 : Chain :=
  ⟨⟨6352005970, 9663676416⟩, 30, [], 30⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6352005970 9663676416 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 5514072 (mod 8388608): B = 6352211026 (mod 9663676416), clock 30, endpoint 84887525 + 129140163 z. -/
def route1405 : Chain :=
  ⟨⟨6352211026, 9663676416⟩, 30, [], 30⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6352211026 9663676416 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 5515822 (mod 8388608): B = 6354227026 (mod 9663676416), clock 30, endpoint 764230187 + 1162261467 z. -/
def route1406 : Chain :=
  ⟨⟨6354227026, 9663676416⟩, 30, [], 30⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6354227026 9663676416 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 5515896 (mod 8388608): B = 6354312274 (mod 9663676416), clock 30, endpoint 2292721319 + 3486784401 z. -/
def route1407 : Chain :=
  ⟨⟨6354312274, 9663676416⟩, 30, [], 30⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6354312274 9663676416 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 5516053 (mod 8388608): B = 6354493138 (mod 9663676416), clock 30, endpoint 254754065 + 387420489 z. -/
def route1408 : Chain :=
  ⟨⟨6354493138, 9663676416⟩, 30, [], 30⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6354493138 9663676416 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 5516392 (mod 8388608): B = 6354883666 (mod 9663676416), clock 30, endpoint 764309162 + 1162261467 z. -/
def route1409 : Chain :=
  ⟨⟨6354883666, 9663676416⟩, 30, [], 30⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6354883666 9663676416 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 5516527 (mod 8388608): B = 6355039186 (mod 9663676416), clock 30, endpoint 28308440 + 43046721 z. -/
def route1410 : Chain :=
  ⟨⟨6355039186, 9663676416⟩, 30, [], 30⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6355039186 9663676416 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 5517041 (mod 8388608): B = 6355631314 (mod 9663676416), clock 30, endpoint 254799695 + 387420489 z. -/
def route1411 : Chain :=
  ⟨⟨6355631314, 9663676416⟩, 30, [], 30⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6355631314 9663676416 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 5517342 (mod 8388608): B = 6355978066 (mod 9663676416), clock 30, endpoint 764440787 + 1162261467 z. -/
def route1412 : Chain :=
  ⟨⟨6355978066, 9663676416⟩, 30, [], 30⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6355978066 9663676416 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 5517413 (mod 8388608): B = 6356059858 (mod 9663676416), clock 30, endpoint 764450624 + 1162261467 z. -/
def route1413 : Chain :=
  ⟨⟨6356059858, 9663676416⟩, 30, [], 30⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6356059858 9663676416 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 5517915 (mod 8388608): B = 6356638162 (mod 9663676416), clock 30, endpoint 254840060 + 387420489 z. -/
def route1414 : Chain :=
  ⟨⟨6356638162, 9663676416⟩, 30, [], 30⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6356638162 9663676416 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 5517923 (mod 8388608): B = 6356647378 (mod 9663676416), clock 30, endpoint 254840429 + 387420489 z. -/
def route1415 : Chain :=
  ⟨⟨6356647378, 9663676416⟩, 30, [], 30⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6356647378 9663676416 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 5518693 (mod 8388608): B = 6357534418 (mod 9663676416), clock 30, endpoint 28319555 + 43046721 z. -/
def route1416 : Chain :=
  ⟨⟨6357534418, 9663676416⟩, 30, [], 30⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6357534418 9663676416 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 5518715 (mod 8388608): B = 6357559762 (mod 9663676416), clock 30, endpoint 84959003 + 129140163 z. -/
def route1417 : Chain :=
  ⟨⟨6357559762, 9663676416⟩, 30, [], 30⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6357559762 9663676416 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 5518915 (mod 8388608): B = 6357790162 (mod 9663676416), clock 30, endpoint 764658731 + 1162261467 z. -/
def route1418 : Chain :=
  ⟨⟨6357790162, 9663676416⟩, 30, [], 30⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6357790162 9663676416 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 5519059 (mod 8388608): B = 6357956050 (mod 9663676416), clock 30, endpoint 764678681 + 1162261467 z. -/
def route1419 : Chain :=
  ⟨⟨6357956050, 9663676416⟩, 30, [], 30⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6357956050 9663676416 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 5519250 (mod 8388608): B = 6358176082 (mod 9663676416), clock 30, endpoint 6882346298 + 10460353203 z. -/
def route1420 : Chain :=
  ⟨⟨6358176082, 9663676416⟩, 30, [], 30⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6358176082 9663676416 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 5519390 (mod 8388608): B = 6358337362 (mod 9663676416), clock 30, endpoint 254908181 + 387420489 z. -/
def route1421 : Chain :=
  ⟨⟨6358337362, 9663676416⟩, 30, [], 30⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6358337362 9663676416 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 5519413 (mod 8388608): B = 6358363858 (mod 9663676416), clock 30, endpoint 84969749 + 129140163 z. -/
def route1422 : Chain :=
  ⟨⟨6358363858, 9663676416⟩, 30, [], 30⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6358363858 9663676416 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 5519423 (mod 8388608): B = 6358375378 (mod 9663676416), clock 30, endpoint 84969902 + 129140163 z. -/
def route1423 : Chain :=
  ⟨⟨6358375378, 9663676416⟩, 30, [], 30⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6358375378 9663676416 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 5519599 (mod 8388608): B = 6358578130 (mod 9663676416), clock 30, endpoint 764753501 + 1162261467 z. -/
def route1424 : Chain :=
  ⟨⟨6358578130, 9663676416⟩, 30, [], 30⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6358578130 9663676416 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 5520335 (mod 8388608): B = 6359426002 (mod 9663676416), clock 30, endpoint 84983942 + 129140163 z. -/
def route1425 : Chain :=
  ⟨⟨6359426002, 9663676416⟩, 30, [], 30⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6359426002 9663676416 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 5520611 (mod 8388608): B = 6359743954 (mod 9663676416), clock 30, endpoint 254964572 + 387420489 z. -/
def route1426 : Chain :=
  ⟨⟨6359743954, 9663676416⟩, 30, [], 30⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6359743954 9663676416 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 5521539 (mod 8388608): B = 6360813010 (mod 9663676416), clock 30, endpoint 2295066872 + 3486784401 z. -/
def route1427 : Chain :=
  ⟨⟨6360813010, 9663676416⟩, 30, [], 30⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6360813010 9663676416 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 5521591 (mod 8388608): B = 6360872914 (mod 9663676416), clock 30, endpoint 6885265457 + 10460353203 z. -/
def route1428 : Chain :=
  ⟨⟨6360872914, 9663676416⟩, 30, [], 30⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6360872914 9663676416 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 5521733 (mod 8388608): B = 6361036498 (mod 9663676416), clock 30, endpoint 9445052 + 14348907 z. -/
def route1429 : Chain :=
  ⟨⟨6361036498, 9663676416⟩, 30, [], 30⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6361036498 9663676416 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 5521770 (mod 8388608): B = 6361079122 (mod 9663676416), clock 30, endpoint 765054296 + 1162261467 z. -/
def route1430 : Chain :=
  ⟨⟨6361079122, 9663676416⟩, 30, [], 30⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6361079122 9663676416 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 5521829 (mod 8388608): B = 6361147090 (mod 9663676416), clock 30, endpoint 255020825 + 387420489 z. -/
def route1431 : Chain :=
  ⟨⟨6361147090, 9663676416⟩, 30, [], 30⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6361147090 9663676416 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 5522135 (mod 8388608): B = 6361499602 (mod 9663676416), clock 30, endpoint 85011653 + 129140163 z. -/
def route1432 : Chain :=
  ⟨⟨6361499602, 9663676416⟩, 30, [], 30⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6361499602 9663676416 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 5522644 (mod 8388608): B = 6362085970 (mod 9663676416), clock 30, endpoint 765175391 + 1162261467 z. -/
def route1433 : Chain :=
  ⟨⟨6362085970, 9663676416⟩, 30, [], 30⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6362085970 9663676416 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 5522698 (mod 8388608): B = 6362148178 (mod 9663676416), clock 30, endpoint 85020320 + 129140163 z. -/
def route1434 : Chain :=
  ⟨⟨6362148178, 9663676416⟩, 30, [], 30⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6362148178 9663676416 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 5523185 (mod 8388608): B = 6362709202 (mod 9663676416), clock 30, endpoint 85027817 + 129140163 z. -/
def route1435 : Chain :=
  ⟨⟨6362709202, 9663676416⟩, 30, [], 30⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6362709202 9663676416 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 5523494 (mod 8388608): B = 6363065170 (mod 9663676416), clock 30, endpoint 255097721 + 387420489 z. -/
def route1436 : Chain :=
  ⟨⟨6363065170, 9663676416⟩, 30, [], 30⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6363065170 9663676416 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 5523603 (mod 8388608): B = 6363190738 (mod 9663676416), clock 30, endpoint 85034252 + 129140163 z. -/
def route1437 : Chain :=
  ⟨⟨6363190738, 9663676416⟩, 30, [], 30⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6363190738 9663676416 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 5523806 (mod 8388608): B = 6363424594 (mod 9663676416), clock 30, endpoint 255112130 + 387420489 z. -/
def route1438 : Chain :=
  ⟨⟨6363424594, 9663676416⟩, 30, [], 30⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6363424594 9663676416 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 5524099 (mod 8388608): B = 6363762130 (mod 9663676416), clock 30, endpoint 765376985 + 1162261467 z. -/
def route1439 : Chain :=
  ⟨⟨6363762130, 9663676416⟩, 30, [], 30⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6363762130 9663676416 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 5524209 (mod 8388608): B = 6363888850 (mod 9663676416), clock 30, endpoint 2296176680 + 3486784401 z. -/
def route1440 : Chain :=
  ⟨⟨6363888850, 9663676416⟩, 30, [], 30⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6363888850 9663676416 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 5524414 (mod 8388608): B = 6364125010 (mod 9663676416), clock 30, endpoint 255140210 + 387420489 z. -/
def route1441 : Chain :=
  ⟨⟨6364125010, 9663676416⟩, 30, [], 30⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6364125010 9663676416 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 5524572 (mod 8388608): B = 6364307026 (mod 9663676416), clock 30, endpoint 255147509 + 387420489 z. -/
def route1442 : Chain :=
  ⟨⟨6364307026, 9663676416⟩, 30, [], 30⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6364307026 9663676416 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 5524631 (mod 8388608): B = 6364374994 (mod 9663676416), clock 30, endpoint 765450695 + 1162261467 z. -/
def route1443 : Chain :=
  ⟨⟨6364374994, 9663676416⟩, 30, [], 30⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6364374994 9663676416 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 5524935 (mod 8388608): B = 6364725202 (mod 9663676416), clock 30, endpoint 765492815 + 1162261467 z. -/
def route1444 : Chain :=
  ⟨⟨6364725202, 9663676416⟩, 30, [], 30⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6364725202 9663676416 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 5525733 (mod 8388608): B = 6365644498 (mod 9663676416), clock 30, endpoint 765603380 + 1162261467 z. -/
def route1445 : Chain :=
  ⟨⟨6365644498, 9663676416⟩, 30, [], 30⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6365644498 9663676416 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 5526264 (mod 8388608): B = 6366256210 (mod 9663676416), clock 30, endpoint 2297030852 + 3486784401 z. -/
def route1446 : Chain :=
  ⟨⟨6366256210, 9663676416⟩, 30, [], 30⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6366256210 9663676416 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 5526788 (mod 8388608): B = 6366859858 (mod 9663676416), clock 30, endpoint 85083284 + 129140163 z. -/
def route1447 : Chain :=
  ⟨⟨6366859858, 9663676416⟩, 30, [], 30⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6366859858 9663676416 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 5527054 (mod 8388608): B = 6367166290 (mod 9663676416), clock 30, endpoint 85087379 + 129140163 z. -/
def route1448 : Chain :=
  ⟨⟨6367166290, 9663676416⟩, 30, [], 30⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6367166290 9663676416 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 5527342 (mod 8388608): B = 6367498066 (mod 9663676416), clock 30, endpoint 765826310 + 1162261467 z. -/
def route1449 : Chain :=
  ⟨⟨6367498066, 9663676416⟩, 30, [], 30⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6367498066 9663676416 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 5527470 (mod 8388608): B = 6367645522 (mod 9663676416), clock 30, endpoint 2297532134 + 3486784401 z. -/
def route1450 : Chain :=
  ⟨⟨6367645522, 9663676416⟩, 30, [], 30⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6367645522 9663676416 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 5527486 (mod 8388608): B = 6367663954 (mod 9663676416), clock 30, endpoint 85094030 + 129140163 z. -/
def route1451 : Chain :=
  ⟨⟨6367663954, 9663676416⟩, 30, [], 30⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6367663954 9663676416 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 5527728 (mod 8388608): B = 6367942738 (mod 9663676416), clock 30, endpoint 255293264 + 387420489 z. -/
def route1452 : Chain :=
  ⟨⟨6367942738, 9663676416⟩, 30, [], 30⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6367942738 9663676416 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 5529009 (mod 8388608): B = 6369418450 (mod 9663676416), clock 30, endpoint 766057277 + 1162261467 z. -/
def route1453 : Chain :=
  ⟨⟨6369418450, 9663676416⟩, 30, [], 30⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6369418450 9663676416 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 5529054 (mod 8388608): B = 6369470290 (mod 9663676416), clock 30, endpoint 766063514 + 1162261467 z. -/
def route1454 : Chain :=
  ⟨⟨6369470290, 9663676416⟩, 30, [], 30⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6369470290 9663676416 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 5529638 (mod 8388608): B = 6370143058 (mod 9663676416), clock 30, endpoint 85127159 + 129140163 z. -/
def route1455 : Chain :=
  ⟨⟨6370143058, 9663676416⟩, 30, [], 30⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6370143058 9663676416 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 5529790 (mod 8388608): B = 6370318162 (mod 9663676416), clock 30, endpoint 85129499 + 129140163 z. -/
def route1456 : Chain :=
  ⟨⟨6370318162, 9663676416⟩, 30, [], 30⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6370318162 9663676416 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 5529979 (mod 8388608): B = 6370535890 (mod 9663676416), clock 30, endpoint 28377470 + 43046721 z. -/
def route1457 : Chain :=
  ⟨⟨6370535890, 9663676416⟩, 30, [], 30⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6370535890 9663676416 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 5530213 (mod 8388608): B = 6370805458 (mod 9663676416), clock 30, endpoint 255408032 + 387420489 z. -/
def route1458 : Chain :=
  ⟨⟨6370805458, 9663676416⟩, 30, [], 30⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6370805458 9663676416 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 5531171 (mod 8388608): B = 6371909074 (mod 9663676416), clock 30, endpoint 255452276 + 387420489 z. -/
def route1459 : Chain :=
  ⟨⟨6371909074, 9663676416⟩, 30, [], 30⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6371909074 9663676416 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 5531454 (mod 8388608): B = 6372235090 (mod 9663676416), clock 30, endpoint 28385039 + 43046721 z. -/
def route1460 : Chain :=
  ⟨⟨6372235090, 9663676416⟩, 30, [], 30⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6372235090 9663676416 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 5531540 (mod 8388608): B = 6372334162 (mod 9663676416), clock 30, endpoint 766407953 + 1162261467 z. -/
def route1461 : Chain :=
  ⟨⟨6372334162, 9663676416⟩, 30, [], 30⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6372334162 9663676416 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 5531627 (mod 8388608): B = 6372434386 (mod 9663676416), clock 30, endpoint 255473336 + 387420489 z. -/
def route1462 : Chain :=
  ⟨⟨6372434386, 9663676416⟩, 30, [], 30⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6372434386 9663676416 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 5531749 (mod 8388608): B = 6372574930 (mod 9663676416), clock 30, endpoint 2299310732 + 3486784401 z. -/
def route1463 : Chain :=
  ⟨⟨6372574930, 9663676416⟩, 30, [], 30⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6372574930 9663676416 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 5531908 (mod 8388608): B = 6372758098 (mod 9663676416), clock 30, endpoint 255486314 + 387420489 z. -/
def route1464 : Chain :=
  ⟨⟨6372758098, 9663676416⟩, 30, [], 30⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6372758098 9663676416 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 5531910 (mod 8388608): B = 6372760402 (mod 9663676416), clock 30, endpoint 28387379 + 43046721 z. -/
def route1465 : Chain :=
  ⟨⟨6372760402, 9663676416⟩, 30, [], 30⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6372760402 9663676416 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 5532007 (mod 8388608): B = 6372872146 (mod 9663676416), clock 30, endpoint 255490886 + 387420489 z. -/
def route1466 : Chain :=
  ⟨⟨6372872146, 9663676416⟩, 30, [], 30⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6372872146 9663676416 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 5532159 (mod 8388608): B = 6373047250 (mod 9663676416), clock 30, endpoint 255497906 + 387420489 z. -/
def route1467 : Chain :=
  ⟨⟨6373047250, 9663676416⟩, 30, [], 30⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6373047250 9663676416 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 5532425 (mod 8388608): B = 6373353682 (mod 9663676416), clock 30, endpoint 255510191 + 387420489 z. -/
def route1468 : Chain :=
  ⟨⟨6373353682, 9663676416⟩, 30, [], 30⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6373353682 9663676416 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 5532473 (mod 8388608): B = 6373408978 (mod 9663676416), clock 30, endpoint 28390268 + 43046721 z. -/
def route1469 : Chain :=
  ⟨⟨6373408978, 9663676416⟩, 30, [], 30⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6373408978 9663676416 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 5532670 (mod 8388608): B = 6373635922 (mod 9663676416), clock 30, endpoint 766564517 + 1162261467 z. -/
def route1470 : Chain :=
  ⟨⟨6373635922, 9663676416⟩, 30, [], 30⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6373635922 9663676416 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 5532681 (mod 8388608): B = 6373648594 (mod 9663676416), clock 30, endpoint 255522014 + 387420489 z. -/
def route1471 : Chain :=
  ⟨⟨6373648594, 9663676416⟩, 30, [], 30⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6373648594 9663676416 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 5533018 (mod 8388608): B = 6374036818 (mod 9663676416), clock 30, endpoint 255537578 + 387420489 z. -/
def route1472 : Chain :=
  ⟨⟨6374036818, 9663676416⟩, 30, [], 30⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6374036818 9663676416 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 5533022 (mod 8388608): B = 6374041426 (mod 9663676416), clock 30, endpoint 766613288 + 1162261467 z. -/
def route1473 : Chain :=
  ⟨⟨6374041426, 9663676416⟩, 30, [], 30⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6374041426 9663676416 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 5533051 (mod 8388608): B = 6374074834 (mod 9663676416), clock 30, endpoint 766617311 + 1162261467 z. -/
def route1474 : Chain :=
  ⟨⟨6374074834, 9663676416⟩, 30, [], 30⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6374074834 9663676416 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 5533413 (mod 8388608): B = 6374491858 (mod 9663676416), clock 30, endpoint 255555821 + 387420489 z. -/
def route1475 : Chain :=
  ⟨⟨6374491858, 9663676416⟩, 30, [], 30⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6374491858 9663676416 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 5533527 (mod 8388608): B = 6374623186 (mod 9663676416), clock 30, endpoint 255561086 + 387420489 z. -/
def route1476 : Chain :=
  ⟨⟨6374623186, 9663676416⟩, 30, [], 30⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6374623186 9663676416 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 5533816 (mod 8388608): B = 6374956114 (mod 9663676416), clock 30, endpoint 255574433 + 387420489 z. -/
def route1477 : Chain :=
  ⟨⟨6374956114, 9663676416⟩, 30, [], 30⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6374956114 9663676416 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 5533863 (mod 8388608): B = 6375010258 (mod 9663676416), clock 30, endpoint 85192202 + 129140163 z. -/
def route1478 : Chain :=
  ⟨⟨6375010258, 9663676416⟩, 30, [], 30⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6375010258 9663676416 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 5534063 (mod 8388608): B = 6375240658 (mod 9663676416), clock 30, endpoint 766757522 + 1162261467 z. -/
def route1479 : Chain :=
  ⟨⟨6375240658, 9663676416⟩, 30, [], 30⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6375240658 9663676416 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 5534183 (mod 8388608): B = 6375378898 (mod 9663676416), clock 30, endpoint 28399043 + 43046721 z. -/
def route1480 : Chain :=
  ⟨⟨6375378898, 9663676416⟩, 30, [], 30⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6375378898 9663676416 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 5534309 (mod 8388608): B = 6375524050 (mod 9663676416), clock 30, endpoint 766791605 + 1162261467 z. -/
def route1481 : Chain :=
  ⟨⟨6375524050, 9663676416⟩, 30, [], 30⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6375524050 9663676416 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 5534659 (mod 8388608): B = 6375927250 (mod 9663676416), clock 30, endpoint 255613367 + 387420489 z. -/
def route1482 : Chain :=
  ⟨⟨6375927250, 9663676416⟩, 30, [], 30⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6375927250 9663676416 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 5534875 (mod 8388608): B = 6376176082 (mod 9663676416), clock 30, endpoint 85207781 + 129140163 z. -/
def route1483 : Chain :=
  ⟨⟨6376176082, 9663676416⟩, 30, [], 30⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6376176082 9663676416 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 5534913 (mod 8388608): B = 6376219858 (mod 9663676416), clock 30, endpoint 85208366 + 129140163 z. -/
def route1484 : Chain :=
  ⟨⟨6376219858, 9663676416⟩, 30, [], 30⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6376219858 9663676416 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 5535336 (mod 8388608): B = 6376707154 (mod 9663676416), clock 30, endpoint 255644633 + 387420489 z. -/
def route1485 : Chain :=
  ⟨⟨6376707154, 9663676416⟩, 30, [], 30⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6376707154 9663676416 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 5535559 (mod 8388608): B = 6376964050 (mod 9663676416), clock 30, endpoint 85218311 + 129140163 z. -/
def route1486 : Chain :=
  ⟨⟨6376964050, 9663676416⟩, 30, [], 30⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6376964050 9663676416 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 5536051 (mod 8388608): B = 6377530834 (mod 9663676416), clock 30, endpoint 2301098888 + 3486784401 z. -/
def route1487 : Chain :=
  ⟨⟨6377530834, 9663676416⟩, 30, [], 30⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6377530834 9663676416 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 5536293 (mod 8388608): B = 6377809618 (mod 9663676416), clock 30, endpoint 255688832 + 387420489 z. -/
def route1488 : Chain :=
  ⟨⟨6377809618, 9663676416⟩, 30, [], 30⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6377809618 9663676416 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 5536521 (mod 8388608): B = 6378072274 (mod 9663676416), clock 30, endpoint 255699362 + 387420489 z. -/
def route1489 : Chain :=
  ⟨⟨6378072274, 9663676416⟩, 30, [], 30⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6378072274 9663676416 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 5536863 (mod 8388608): B = 6378466258 (mod 9663676416), clock 30, endpoint 767145467 + 1162261467 z. -/
def route1490 : Chain :=
  ⟨⟨6378466258, 9663676416⟩, 30, [], 30⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6378466258 9663676416 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 5537193 (mod 8388608): B = 6378846418 (mod 9663676416), clock 30, endpoint 85243466 + 129140163 z. -/
def route1491 : Chain :=
  ⟨⟨6378846418, 9663676416⟩, 30, [], 30⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6378846418 9663676416 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 5537201 (mod 8388608): B = 6378855634 (mod 9663676416), clock 30, endpoint 2301576893 + 3486784401 z. -/
def route1492 : Chain :=
  ⟨⟨6378855634, 9663676416⟩, 30, [], 30⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6378855634 9663676416 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 5537535 (mod 8388608): B = 6379240402 (mod 9663676416), clock 30, endpoint 85248731 + 129140163 z. -/
def route1493 : Chain :=
  ⟨⟨6379240402, 9663676416⟩, 30, [], 30⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6379240402 9663676416 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 5537844 (mod 8388608): B = 6379596370 (mod 9663676416), clock 30, endpoint 255760463 + 387420489 z. -/
def route1494 : Chain :=
  ⟨⟨6379596370, 9663676416⟩, 30, [], 30⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6379596370 9663676416 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 5538126 (mod 8388608): B = 6379921234 (mod 9663676416), clock 30, endpoint 2301961376 + 3486784401 z. -/
def route1495 : Chain :=
  ⟨⟨6379921234, 9663676416⟩, 30, [], 30⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6379921234 9663676416 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 5538264 (mod 8388608): B = 6380080210 (mod 9663676416), clock 30, endpoint 767339579 + 1162261467 z. -/
def route1496 : Chain :=
  ⟨⟨6380080210, 9663676416⟩, 30, [], 30⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6380080210 9663676416 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 5538414 (mod 8388608): B = 6380253010 (mod 9663676416), clock 30, endpoint 2302081085 + 3486784401 z. -/
def route1497 : Chain :=
  ⟨⟨6380253010, 9663676416⟩, 30, [], 30⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6380253010 9663676416 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 5538642 (mod 8388608): B = 6380515666 (mod 9663676416), clock 30, endpoint 255797318 + 387420489 z. -/
def route1498 : Chain :=
  ⟨⟨6380515666, 9663676416⟩, 30, [], 30⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6380515666 9663676416 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 5538687 (mod 8388608): B = 6380567506 (mod 9663676416), clock 30, endpoint 255799397 + 387420489 z. -/
def route1499 : Chain :=
  ⟨⟨6380567506, 9663676416⟩, 30, [], 30⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6380567506 9663676416 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 5538726 (mod 8388608): B = 6380612434 (mod 9663676416), clock 30, endpoint 255801197 + 387420489 z. -/
def route1500 : Chain :=
  ⟨⟨6380612434, 9663676416⟩, 30, [], 30⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6380612434 9663676416 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 5538916 (mod 8388608): B = 6380831314 (mod 9663676416), clock 30, endpoint 255809972 + 387420489 z. -/
def route1501 : Chain :=
  ⟨⟨6380831314, 9663676416⟩, 30, [], 30⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6380831314 9663676416 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 5539029 (mod 8388608): B = 6380961490 (mod 9663676416), clock 30, endpoint 255815192 + 387420489 z. -/
def route1502 : Chain :=
  ⟨⟨6380961490, 9663676416⟩, 30, [], 30⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6380961490 9663676416 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 5539218 (mod 8388608): B = 6381179218 (mod 9663676416), clock 30, endpoint 2302415273 + 3486784401 z. -/
def route1503 : Chain :=
  ⟨⟨6381179218, 9663676416⟩, 30, [], 30⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6381179218 9663676416 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 5539242 (mod 8388608): B = 6381206866 (mod 9663676416), clock 30, endpoint 767475083 + 1162261467 z. -/
def route1504 : Chain :=
  ⟨⟨6381206866, 9663676416⟩, 30, [], 30⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6381206866 9663676416 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 5539338 (mod 8388608): B = 6381317458 (mod 9663676416), clock 30, endpoint 767488385 + 1162261467 z. -/
def route1505 : Chain :=
  ⟨⟨6381317458, 9663676416⟩, 30, [], 30⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6381317458 9663676416 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 5539562 (mod 8388608): B = 6381575506 (mod 9663676416), clock 30, endpoint 255839807 + 387420489 z. -/
def route1506 : Chain :=
  ⟨⟨6381575506, 9663676416⟩, 30, [], 30⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6381575506 9663676416 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 5539592 (mod 8388608): B = 6381610066 (mod 9663676416), clock 30, endpoint 255841193 + 387420489 z. -/
def route1507 : Chain :=
  ⟨⟨6381610066, 9663676416⟩, 30, [], 30⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6381610066 9663676416 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 5539752 (mod 8388608): B = 6381794386 (mod 9663676416), clock 30, endpoint 255848582 + 387420489 z. -/
def route1508 : Chain :=
  ⟨⟨6381794386, 9663676416⟩, 30, [], 30⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6381794386 9663676416 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 5540094 (mod 8388608): B = 6382188370 (mod 9663676416), clock 30, endpoint 255864377 + 387420489 z. -/
def route1509 : Chain :=
  ⟨⟨6382188370, 9663676416⟩, 30, [], 30⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6382188370 9663676416 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 5540664 (mod 8388608): B = 6382845010 (mod 9663676416), clock 30, endpoint 255890702 + 387420489 z. -/
def route1510 : Chain :=
  ⟨⟨6382845010, 9663676416⟩, 30, [], 30⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6382845010 9663676416 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 5541006 (mod 8388608): B = 6383238994 (mod 9663676416), clock 30, endpoint 255906497 + 387420489 z. -/
def route1511 : Chain :=
  ⟨⟨6383238994, 9663676416⟩, 30, [], 30⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6383238994 9663676416 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 5541223 (mod 8388608): B = 6383488978 (mod 9663676416), clock 30, endpoint 767749556 + 1162261467 z. -/
def route1512 : Chain :=
  ⟨⟨6383488978, 9663676416⟩, 30, [], 30⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6383488978 9663676416 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 5541765 (mod 8388608): B = 6384113362 (mod 9663676416), clock 30, endpoint 255941552 + 387420489 z. -/
def route1513 : Chain :=
  ⟨⟨6384113362, 9663676416⟩, 30, [], 30⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6384113362 9663676416 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 5542982 (mod 8388608): B = 6385515346 (mod 9663676416), clock 30, endpoint 255997757 + 387420489 z. -/
def route1514 : Chain :=
  ⟨⟨6385515346, 9663676416⟩, 30, [], 30⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6385515346 9663676416 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 5543250 (mod 8388608): B = 6385824082 (mod 9663676416), clock 30, endpoint 768030401 + 1162261467 z. -/
def route1515 : Chain :=
  ⟨⟨6385824082, 9663676416⟩, 30, [], 30⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6385824082 9663676416 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 5543326 (mod 8388608): B = 6385911634 (mod 9663676416), clock 30, endpoint 768040931 + 1162261467 z. -/
def route1516 : Chain :=
  ⟨⟨6385911634, 9663676416⟩, 30, [], 30⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6385911634 9663676416 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 5543554 (mod 8388608): B = 6386174290 (mod 9663676416), clock 30, endpoint 768072521 + 1162261467 z. -/
def route1517 : Chain :=
  ⟨⟨6386174290, 9663676416⟩, 30, [], 30⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6386174290 9663676416 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 5543636 (mod 8388608): B = 6386268754 (mod 9663676416), clock 30, endpoint 256027961 + 387420489 z. -/
def route1518 : Chain :=
  ⟨⟨6386268754, 9663676416⟩, 30, [], 30⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6386268754 9663676416 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 5543798 (mod 8388608): B = 6386455378 (mod 9663676416), clock 30, endpoint 85345148 + 129140163 z. -/
def route1519 : Chain :=
  ⟨⟨6386455378, 9663676416⟩, 30, [], 30⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6386455378 9663676416 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 5543992 (mod 8388608): B = 6386678866 (mod 9663676416), clock 30, endpoint 2304399620 + 3486784401 z. -/
def route1520 : Chain :=
  ⟨⟨6386678866, 9663676416⟩, 30, [], 30⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6386678866 9663676416 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 5545247 (mod 8388608): B = 6388124626 (mod 9663676416), clock 30, endpoint 256102364 + 387420489 z. -/
def route1521 : Chain :=
  ⟨⟨6388124626, 9663676416⟩, 30, [], 30⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6388124626 9663676416 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 5545639 (mod 8388608): B = 6388576210 (mod 9663676416), clock 30, endpoint 768361403 + 1162261467 z. -/
def route1522 : Chain :=
  ⟨⟨6388576210, 9663676416⟩, 30, [], 30⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6388576210 9663676416 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 5545943 (mod 8388608): B = 6388926418 (mod 9663676416), clock 30, endpoint 768403523 + 1162261467 z. -/
def route1523 : Chain :=
  ⟨⟨6388926418, 9663676416⟩, 30, [], 30⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6388926418 9663676416 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 5546032 (mod 8388608): B = 6389028946 (mod 9663676416), clock 30, endpoint 28459847 + 43046721 z. -/
def route1524 : Chain :=
  ⟨⟨6389028946, 9663676416⟩, 30, [], 30⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6389028946 9663676416 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 5546247 (mod 8388608): B = 6389276626 (mod 9663676416), clock 30, endpoint 6916010789 + 10460353203 z. -/
def route1525 : Chain :=
  ⟨⟨6389276626, 9663676416⟩, 30, [], 30⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6389276626 9663676416 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 5546831 (mod 8388608): B = 6389949394 (mod 9663676416), clock 30, endpoint 768526562 + 1162261467 z. -/
def route1526 : Chain :=
  ⟨⟨6389949394, 9663676416⟩, 30, [], 30⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6389949394 9663676416 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 5547071 (mod 8388608): B = 6390225874 (mod 9663676416), clock 30, endpoint 256186604 + 387420489 z. -/
def route1527 : Chain :=
  ⟨⟨6390225874, 9663676416⟩, 30, [], 30⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6390225874 9663676416 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 5547201 (mod 8388608): B = 6390375634 (mod 9663676416), clock 30, endpoint 2305733465 + 3486784401 z. -/
def route1528 : Chain :=
  ⟨⟨6390375634, 9663676416⟩, 30, [], 30⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6390375634 9663676416 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 5547218 (mod 8388608): B = 6390395218 (mod 9663676416), clock 30, endpoint 2305740530 + 3486784401 z. -/
def route1529 : Chain :=
  ⟨⟨6390395218, 9663676416⟩, 30, [], 30⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6390395218 9663676416 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 5547279 (mod 8388608): B = 6390465490 (mod 9663676416), clock 30, endpoint 28466246 + 43046721 z. -/
def route1530 : Chain :=
  ⟨⟨6390465490, 9663676416⟩, 30, [], 30⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6390465490 9663676416 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 5547475 (mod 8388608): B = 6390691282 (mod 9663676416), clock 30, endpoint 768615785 + 1162261467 z. -/
def route1531 : Chain :=
  ⟨⟨6390691282, 9663676416⟩, 30, [], 30⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6390691282 9663676416 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 5547538 (mod 8388608): B = 6390763858 (mod 9663676416), clock 30, endpoint 6917620619 + 10460353203 z. -/
def route1532 : Chain :=
  ⟨⟨6390763858, 9663676416⟩, 30, [], 30⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6390763858 9663676416 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 5547679 (mod 8388608): B = 6390926290 (mod 9663676416), clock 30, endpoint 256214684 + 387420489 z. -/
def route1533 : Chain :=
  ⟨⟨6390926290, 9663676416⟩, 30, [], 30⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6390926290 9663676416 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 5547765 (mod 8388608): B = 6391025362 (mod 9663676416), clock 30, endpoint 85406219 + 129140163 z. -/
def route1534 : Chain :=
  ⟨⟨6391025362, 9663676416⟩, 30, [], 30⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6391025362 9663676416 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 5547839 (mod 8388608): B = 6391110610 (mod 9663676416), clock 30, endpoint 256222073 + 387420489 z. -/
def route1535 : Chain :=
  ⟨⟨6391110610, 9663676416⟩, 30, [], 30⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6391110610 9663676416 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 5547881 (mod 8388608): B = 6391158994 (mod 9663676416), clock 30, endpoint 768672038 + 1162261467 z. -/
def route1536 : Chain :=
  ⟨⟨6391158994, 9663676416⟩, 30, [], 30⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6391158994 9663676416 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 5547946 (mod 8388608): B = 6391233874 (mod 9663676416), clock 30, endpoint 2306043128 + 3486784401 z. -/
def route1537 : Chain :=
  ⟨⟨6391233874, 9663676416⟩, 30, [], 30⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6391233874 9663676416 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 5547983 (mod 8388608): B = 6391276498 (mod 9663676416), clock 30, endpoint 256228724 + 387420489 z. -/
def route1538 : Chain :=
  ⟨⟨6391276498, 9663676416⟩, 30, [], 30⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6391276498 9663676416 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 5548170 (mod 8388608): B = 6391491922 (mod 9663676416), clock 30, endpoint 768712079 + 1162261467 z. -/
def route1539 : Chain :=
  ⟨⟨6391491922, 9663676416⟩, 30, [], 30⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6391491922 9663676416 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 5548420 (mod 8388608): B = 6391779922 (mod 9663676416), clock 30, endpoint 768746720 + 1162261467 z. -/
def route1540 : Chain :=
  ⟨⟨6391779922, 9663676416⟩, 30, [], 30⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6391779922 9663676416 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 5548626 (mod 8388608): B = 6392017234 (mod 9663676416), clock 30, endpoint 768775259 + 1162261467 z. -/
def route1541 : Chain :=
  ⟨⟨6392017234, 9663676416⟩, 30, [], 30⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6392017234 9663676416 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 5548679 (mod 8388608): B = 6392078290 (mod 9663676416), clock 30, endpoint 768782603 + 1162261467 z. -/
def route1542 : Chain :=
  ⟨⟨6392078290, 9663676416⟩, 30, [], 30⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6392078290 9663676416 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 5548782 (mod 8388608): B = 6392196946 (mod 9663676416), clock 30, endpoint 2306390618 + 3486784401 z. -/
def route1543 : Chain :=
  ⟨⟨6392196946, 9663676416⟩, 30, [], 30⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6392196946 9663676416 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 5548816 (mod 8388608): B = 6392236114 (mod 9663676416), clock 30, endpoint 768801584 + 1162261467 z. -/
def route1544 : Chain :=
  ⟨⟨6392236114, 9663676416⟩, 30, [], 30⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6392236114 9663676416 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 5549011 (mod 8388608): B = 6392460754 (mod 9663676416), clock 30, endpoint 85425401 + 129140163 z. -/
def route1545 : Chain :=
  ⟨⟨6392460754, 9663676416⟩, 30, [], 30⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6392460754 9663676416 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 5549055 (mod 8388608): B = 6392511442 (mod 9663676416), clock 30, endpoint 256278233 + 387420489 z. -/
def route1546 : Chain :=
  ⟨⟨6392511442, 9663676416⟩, 30, [], 30⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6392511442 9663676416 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 5549331 (mod 8388608): B = 6392829394 (mod 9663676416), clock 30, endpoint 28476776 + 43046721 z. -/
def route1547 : Chain :=
  ⟨⟨6392829394, 9663676416⟩, 30, [], 30⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6392829394 9663676416 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 5549880 (mod 8388608): B = 6393461842 (mod 9663676416), clock 30, endpoint 768949004 + 1162261467 z. -/
def route1548 : Chain :=
  ⟨⟨6393461842, 9663676416⟩, 30, [], 30⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6393461842 9663676416 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 5549918 (mod 8388608): B = 6393505618 (mod 9663676416), clock 30, endpoint 768954269 + 1162261467 z. -/
def route1549 : Chain :=
  ⟨⟨6393505618, 9663676416⟩, 30, [], 30⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6393505618 9663676416 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 5550750 (mod 8388608): B = 6394464082 (mod 9663676416), clock 30, endpoint 256356515 + 387420489 z. -/
def route1550 : Chain :=
  ⟨⟨6394464082, 9663676416⟩, 30, [], 30⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6394464082 9663676416 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 5550821 (mod 8388608): B = 6394545874 (mod 9663676416), clock 30, endpoint 85453265 + 129140163 z. -/
def route1551 : Chain :=
  ⟨⟨6394545874, 9663676416⟩, 30, [], 30⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6394545874 9663676416 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 5550891 (mod 8388608): B = 6394626514 (mod 9663676416), clock 30, endpoint 769089080 + 1162261467 z. -/
def route1552 : Chain :=
  ⟨⟨6394626514, 9663676416⟩, 30, [], 30⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6394626514 9663676416 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 5551183 (mod 8388608): B = 6394962898 (mod 9663676416), clock 30, endpoint 256376513 + 387420489 z. -/
def route1553 : Chain :=
  ⟨⟨6394962898, 9663676416⟩, 30, [], 30⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6394962898 9663676416 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 5551263 (mod 8388608): B = 6395055058 (mod 9663676416), clock 30, endpoint 769140623 + 1162261467 z. -/
def route1554 : Chain :=
  ⟨⟨6395055058, 9663676416⟩, 30, [], 30⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6395055058 9663676416 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 5551277 (mod 8388608): B = 6395071186 (mod 9663676416), clock 30, endpoint 85460285 + 129140163 z. -/
def route1555 : Chain :=
  ⟨⟨6395071186, 9663676416⟩, 30, [], 30⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6395071186 9663676416 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 5551315 (mod 8388608): B = 6395114962 (mod 9663676416), clock 30, endpoint 85460870 + 129140163 z. -/
def route1556 : Chain :=
  ⟨⟨6395114962, 9663676416⟩, 30, [], 30⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6395114962 9663676416 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 5551405 (mod 8388608): B = 6395218642 (mod 9663676416), clock 30, endpoint 85462256 + 129140163 z. -/
def route1557 : Chain :=
  ⟨⟨6395218642, 9663676416⟩, 30, [], 30⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6395218642 9663676416 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 5551679 (mod 8388608): B = 6395534290 (mod 9663676416), clock 30, endpoint 769198259 + 1162261467 z. -/
def route1558 : Chain :=
  ⟨⟨6395534290, 9663676416⟩, 30, [], 30⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6395534290 9663676416 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 5551725 (mod 8388608): B = 6395587282 (mod 9663676416), clock 30, endpoint 28489061 + 43046721 z. -/
def route1559 : Chain :=
  ⟨⟨6395587282, 9663676416⟩, 30, [], 30⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6395587282 9663676416 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 5552089 (mod 8388608): B = 6396006610 (mod 9663676416), clock 30, endpoint 85472786 + 129140163 z. -/
def route1560 : Chain :=
  ⟨⟨6396006610, 9663676416⟩, 30, [], 30⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6396006610 9663676416 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 5552422 (mod 8388608): B = 6396390226 (mod 9663676416), clock 30, endpoint 256433735 + 387420489 z. -/
def route1561 : Chain :=
  ⟨⟨6396390226, 9663676416⟩, 30, [], 30⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6396390226 9663676416 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 5552773 (mod 8388608): B = 6396794578 (mod 9663676416), clock 30, endpoint 85483316 + 129140163 z. -/
def route1562 : Chain :=
  ⟨⟨6396794578, 9663676416⟩, 30, [], 30⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6396794578 9663676416 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 5553139 (mod 8388608): B = 6397216210 (mod 9663676416), clock 30, endpoint 85488950 + 129140163 z. -/
def route1563 : Chain :=
  ⟨⟨6397216210, 9663676416⟩, 30, [], 30⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6397216210 9663676416 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 5553214 (mod 8388608): B = 6397302610 (mod 9663676416), clock 30, endpoint 28496702 + 43046721 z. -/
def route1564 : Chain :=
  ⟨⟨6397302610, 9663676416⟩, 30, [], 30⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6397302610 9663676416 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 5553215 (mod 8388608): B = 6397303762 (mod 9663676416), clock 30, endpoint 85490120 + 129140163 z. -/
def route1565 : Chain :=
  ⟨⟨6397303762, 9663676416⟩, 30, [], 30⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6397303762 9663676416 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 5553595 (mod 8388608): B = 6397741522 (mod 9663676416), clock 30, endpoint 85495970 + 129140163 z. -/
def route1566 : Chain :=
  ⟨⟨6397741522, 9663676416⟩, 30, [], 30⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6397741522 9663676416 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 5553823 (mod 8388608): B = 6398004178 (mod 9663676416), clock 30, endpoint 85499480 + 129140163 z. -/
def route1567 : Chain :=
  ⟨⟨6398004178, 9663676416⟩, 30, [], 30⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6398004178 9663676416 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 5554117 (mod 8388608): B = 6398342866 (mod 9663676416), clock 30, endpoint 256512017 + 387420489 z. -/
def route1568 : Chain :=
  ⟨⟨6398342866, 9663676416⟩, 30, [], 30⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6398342866 9663676416 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 5554216 (mod 8388608): B = 6398456914 (mod 9663676416), clock 30, endpoint 256516589 + 387420489 z. -/
def route1569 : Chain :=
  ⟨⟨6398456914, 9663676416⟩, 30, [], 30⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6398456914 9663676416 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 5554519 (mod 8388608): B = 6398805970 (mod 9663676416), clock 30, endpoint 256530584 + 387420489 z. -/
def route1570 : Chain :=
  ⟨⟨6398805970, 9663676416⟩, 30, [], 30⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6398805970 9663676416 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 5554735 (mod 8388608): B = 6399054802 (mod 9663676416), clock 30, endpoint 85513520 + 129140163 z. -/
def route1571 : Chain :=
  ⟨⟨6399054802, 9663676416⟩, 30, [], 30⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6399054802 9663676416 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 5554942 (mod 8388608): B = 6399293266 (mod 9663676416), clock 30, endpoint 769650356 + 1162261467 z. -/
def route1572 : Chain :=
  ⟨⟨6399293266, 9663676416⟩, 30, [], 30⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6399293266 9663676416 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 5555077 (mod 8388608): B = 6399448786 (mod 9663676416), clock 30, endpoint 85518785 + 129140163 z. -/
def route1573 : Chain :=
  ⟨⟨6399448786, 9663676416⟩, 30, [], 30⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6399448786 9663676416 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 5555191 (mod 8388608): B = 6399580114 (mod 9663676416), clock 30, endpoint 85520540 + 129140163 z. -/
def route1574 : Chain :=
  ⟨⟨6399580114, 9663676416⟩, 30, [], 30⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6399580114 9663676416 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 5555246 (mod 8388608): B = 6399643474 (mod 9663676416), clock 30, endpoint 769692476 + 1162261467 z. -/
def route1575 : Chain :=
  ⟨⟨6399643474, 9663676416⟩, 30, [], 30⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6399643474 9663676416 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 5555378 (mod 8388608): B = 6399795538 (mod 9663676416), clock 30, endpoint 769710764 + 1162261467 z. -/
def route1576 : Chain :=
  ⟨⟨6399795538, 9663676416⟩, 30, [], 30⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6399795538 9663676416 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 5555470 (mod 8388608): B = 6399901522 (mod 9663676416), clock 30, endpoint 256574504 + 387420489 z. -/
def route1577 : Chain :=
  ⟨⟨6399901522, 9663676416⟩, 30, [], 30⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6399901522 9663676416 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 5555512 (mod 8388608): B = 6399949906 (mod 9663676416), clock 30, endpoint 769729331 + 1162261467 z. -/
def route1578 : Chain :=
  ⟨⟨6399949906, 9663676416⟩, 30, [], 30⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6399949906 9663676416 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 5555875 (mod 8388608): B = 6400368082 (mod 9663676416), clock 30, endpoint 85531070 + 129140163 z. -/
def route1579 : Chain :=
  ⟨⟨6400368082, 9663676416⟩, 30, [], 30⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6400368082 9663676416 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 5555987 (mod 8388608): B = 6400497106 (mod 9663676416), clock 30, endpoint 2309385431 + 3486784401 z. -/
def route1580 : Chain :=
  ⟨⟨6400497106, 9663676416⟩, 30, [], 30⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6400497106 9663676416 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 5556549 (mod 8388608): B = 6401144530 (mod 9663676416), clock 30, endpoint 85541447 + 129140163 z. -/
def route1581 : Chain :=
  ⟨⟨6401144530, 9663676416⟩, 30, [], 30⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6401144530 9663676416 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 5556766 (mod 8388608): B = 6401394514 (mod 9663676416), clock 30, endpoint 769903076 + 1162261467 z. -/
def route1582 : Chain :=
  ⟨⟨6401394514, 9663676416⟩, 30, [], 30⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6401394514 9663676416 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 5557243 (mod 8388608): B = 6401944018 (mod 9663676416), clock 30, endpoint 85552130 + 129140163 z. -/
def route1583 : Chain :=
  ⟨⟨6401944018, 9663676416⟩, 30, [], 30⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6401944018 9663676416 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 5557587 (mod 8388608): B = 6402340306 (mod 9663676416), clock 30, endpoint 770016827 + 1162261467 z. -/
def route1584 : Chain :=
  ⟨⟨6402340306, 9663676416⟩, 30, [], 30⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6402340306 9663676416 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 5557692 (mod 8388608): B = 6402461266 (mod 9663676416), clock 30, endpoint 85559042 + 129140163 z. -/
def route1585 : Chain :=
  ⟨⟨6402461266, 9663676416⟩, 30, [], 30⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6402461266 9663676416 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 5558066 (mod 8388608): B = 6402892114 (mod 9663676416), clock 30, endpoint 770083193 + 1162261467 z. -/
def route1586 : Chain :=
  ⟨⟨6402892114, 9663676416⟩, 30, [], 30⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6402892114 9663676416 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 5558324 (mod 8388608): B = 6403189330 (mod 9663676416), clock 30, endpoint 770118941 + 1162261467 z. -/
def route1587 : Chain :=
  ⟨⟨6403189330, 9663676416⟩, 30, [], 30⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6403189330 9663676416 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 5558419 (mod 8388608): B = 6403298770 (mod 9663676416), clock 30, endpoint 256710701 + 387420489 z. -/
def route1588 : Chain :=
  ⟨⟨6403298770, 9663676416⟩, 30, [], 30⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6403298770 9663676416 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 5558438 (mod 8388608): B = 6403320658 (mod 9663676416), clock 30, endpoint 770134736 + 1162261467 z. -/
def route1589 : Chain :=
  ⟨⟨6403320658, 9663676416⟩, 30, [], 30⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6403320658 9663676416 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 5558830 (mod 8388608): B = 6403772242 (mod 9663676416), clock 30, endpoint 20795104262 + 31381059609 z. -/
def route1590 : Chain :=
  ⟨⟨6403772242, 9663676416⟩, 30, [], 30⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6403772242 9663676416 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 5558832 (mod 8388608): B = 6403774546 (mod 9663676416), clock 30, endpoint 85576592 + 129140163 z. -/
def route1591 : Chain :=
  ⟨⟨6403774546, 9663676416⟩, 30, [], 30⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6403774546 9663676416 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 5558951 (mod 8388608): B = 6403911634 (mod 9663676416), clock 30, endpoint 256735271 + 387420489 z. -/
def route1592 : Chain :=
  ⟨⟨6403911634, 9663676416⟩, 30, [], 30⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6403911634 9663676416 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 5559082 (mod 8388608): B = 6404062546 (mod 9663676416), clock 30, endpoint 770223962 + 1162261467 z. -/
def route1593 : Chain :=
  ⟨⟨6404062546, 9663676416⟩, 30, [], 30⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6404062546 9663676416 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 5559350 (mod 8388608): B = 6404371282 (mod 9663676416), clock 30, endpoint 770261096 + 1162261467 z. -/
def route1594 : Chain :=
  ⟨⟨6404371282, 9663676416⟩, 30, [], 30⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6404371282 9663676416 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 5559704 (mod 8388608): B = 6404779090 (mod 9663676416), clock 30, endpoint 2310930425 + 3486784401 z. -/
def route1595 : Chain :=
  ⟨⟨6404779090, 9663676416⟩, 30, [], 30⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6404779090 9663676416 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 5560378 (mod 8388608): B = 6405555538 (mod 9663676416), clock 30, endpoint 2311210577 + 3486784401 z. -/
def route1596 : Chain :=
  ⟨⟨6405555538, 9663676416⟩, 30, [], 30⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6405555538 9663676416 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 5561059 (mod 8388608): B = 6406340050 (mod 9663676416), clock 30, endpoint 28536959 + 43046721 z. -/
def route1597 : Chain :=
  ⟨⟨6406340050, 9663676416⟩, 30, [], 30⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6406340050 9663676416 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 5561245 (mod 8388608): B = 6406554322 (mod 9663676416), clock 30, endpoint 256841219 + 387420489 z. -/
def route1598 : Chain :=
  ⟨⟨6406554322, 9663676416⟩, 30, [], 30⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6406554322 9663676416 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 5561287 (mod 8388608): B = 6406602706 (mod 9663676416), clock 30, endpoint 28538129 + 43046721 z. -/
def route1599 : Chain :=
  ⟨⟨6406602706, 9663676416⟩, 30, [], 30⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6406602706 9663676416 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 5561414 (mod 8388608): B = 6406749010 (mod 9663676416), clock 30, endpoint 2311641200 + 3486784401 z. -/
def route1600 : Chain :=
  ⟨⟨6406749010, 9663676416⟩, 30, [], 30⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6406749010 9663676416 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 5563143 (mod 8388608): B = 6408740818 (mod 9663676416), clock 30, endpoint 770786624 + 1162261467 z. -/
def route1601 : Chain :=
  ⟨⟨6408740818, 9663676416⟩, 30, [], 30⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6408740818 9663676416 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 5563546 (mod 8388608): B = 6409205074 (mod 9663676416), clock 30, endpoint 770842460 + 1162261467 z. -/
def route1602 : Chain :=
  ⟨⟨6409205074, 9663676416⟩, 30, [], 30⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6409205074 9663676416 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 5563639 (mod 8388608): B = 6409312210 (mod 9663676416), clock 30, endpoint 256951784 + 387420489 z. -/
def route1603 : Chain :=
  ⟨⟨6409312210, 9663676416⟩, 30, [], 30⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6409312210 9663676416 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 5563671 (mod 8388608): B = 6409349074 (mod 9663676416), clock 30, endpoint 256953260 + 387420489 z. -/
def route1604 : Chain :=
  ⟨⟨6409349074, 9663676416⟩, 30, [], 30⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6409349074 9663676416 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 5563713 (mod 8388608): B = 6409397458 (mod 9663676416), clock 30, endpoint 770865599 + 1162261467 z. -/
def route1605 : Chain :=
  ⟨⟨6409397458, 9663676416⟩, 30, [], 30⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6409397458 9663676416 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 5563815 (mod 8388608): B = 6409514962 (mod 9663676416), clock 30, endpoint 256959911 + 387420489 z. -/
def route1606 : Chain :=
  ⟨⟨6409514962, 9663676416⟩, 30, [], 30⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6409514962 9663676416 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 5563974 (mod 8388608): B = 6409698130 (mod 9663676416), clock 30, endpoint 256967255 + 387420489 z. -/
def route1607 : Chain :=
  ⟨⟨6409698130, 9663676416⟩, 30, [], 30⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6409698130 9663676416 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 5564271 (mod 8388608): B = 6410040274 (mod 9663676416), clock 30, endpoint 256980971 + 387420489 z. -/
def route1608 : Chain :=
  ⟨⟨6410040274, 9663676416⟩, 30, [], 30⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6410040274 9663676416 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 5564344 (mod 8388608): B = 6410124370 (mod 9663676416), clock 30, endpoint 770953025 + 1162261467 z. -/
def route1609 : Chain :=
  ⟨⟨6410124370, 9663676416⟩, 30, [], 30⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6410124370 9663676416 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 5564458 (mod 8388608): B = 6410255698 (mod 9663676416), clock 30, endpoint 770968820 + 1162261467 z. -/
def route1610 : Chain :=
  ⟨⟨6410255698, 9663676416⟩, 30, [], 30⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6410255698 9663676416 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 5564665 (mod 8388608): B = 6410494162 (mod 9663676416), clock 30, endpoint 256999169 + 387420489 z. -/
def route1611 : Chain :=
  ⟨⟨6410494162, 9663676416⟩, 30, [], 30⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6410494162 9663676416 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 5565007 (mod 8388608): B = 6410888146 (mod 9663676416), clock 30, endpoint 257014964 + 387420489 z. -/
def route1612 : Chain :=
  ⟨⟨6410888146, 9663676416⟩, 30, [], 30⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6410888146 9663676416 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 5565032 (mod 8388608): B = 6410916946 (mod 9663676416), clock 30, endpoint 2313145046 + 3486784401 z. -/
def route1613 : Chain :=
  ⟨⟨6410916946, 9663676416⟩, 30, [], 30⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6410916946 9663676416 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 5565854 (mod 8388608): B = 6411863890 (mod 9663676416), clock 30, endpoint 771162239 + 1162261467 z. -/
def route1614 : Chain :=
  ⟨⟨6411863890, 9663676416⟩, 30, [], 30⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6411863890 9663676416 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 5565883 (mod 8388608): B = 6411897298 (mod 9663676416), clock 30, endpoint 85685141 + 129140163 z. -/
def route1615 : Chain :=
  ⟨⟨6411897298, 9663676416⟩, 30, [], 30⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6411897298 9663676416 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 5566075 (mod 8388608): B = 6412118482 (mod 9663676416), clock 30, endpoint 28562699 + 43046721 z. -/
def route1616 : Chain :=
  ⟨⟨6412118482, 9663676416⟩, 30, [], 30⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6412118482 9663676416 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 5566310 (mod 8388608): B = 6412389202 (mod 9663676416), clock 30, endpoint 771225419 + 1162261467 z. -/
def route1617 : Chain :=
  ⟨⟨6412389202, 9663676416⟩, 30, [], 30⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6412389202 9663676416 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 5566354 (mod 8388608): B = 6412439890 (mod 9663676416), clock 30, endpoint 257077172 + 387420489 z. -/
def route1618 : Chain :=
  ⟨⟨6412439890, 9663676416⟩, 30, [], 30⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6412439890 9663676416 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 5566425 (mod 8388608): B = 6412521682 (mod 9663676416), clock 30, endpoint 85693484 + 129140163 z. -/
def route1619 : Chain :=
  ⟨⟨6412521682, 9663676416⟩, 30, [], 30⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6412521682 9663676416 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 5566723 (mod 8388608): B = 6412864978 (mod 9663676416), clock 30, endpoint 771282641 + 1162261467 z. -/
def route1620 : Chain :=
  ⟨⟨6412864978, 9663676416⟩, 30, [], 30⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6412864978 9663676416 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 5566936 (mod 8388608): B = 6413110354 (mod 9663676416), clock 30, endpoint 6941809370 + 10460353203 z. -/
def route1621 : Chain :=
  ⟨⟨6413110354, 9663676416⟩, 30, [], 30⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6413110354 9663676416 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 5567323 (mod 8388608): B = 6413556178 (mod 9663676416), clock 30, endpoint 771365774 + 1162261467 z. -/
def route1622 : Chain :=
  ⟨⟨6413556178, 9663676416⟩, 30, [], 30⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6413556178 9663676416 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 5567875 (mod 8388608): B = 6414192082 (mod 9663676416), clock 30, endpoint 771442253 + 1162261467 z. -/
def route1623 : Chain :=
  ⟨⟨6414192082, 9663676416⟩, 30, [], 30⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6414192082 9663676416 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 5568277 (mod 8388608): B = 6414655186 (mod 9663676416), clock 30, endpoint 85721996 + 129140163 z. -/
def route1624 : Chain :=
  ⟨⟨6414655186, 9663676416⟩, 30, [], 30⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6414655186 9663676416 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 5568348 (mod 8388608): B = 6414736978 (mod 9663676416), clock 30, endpoint 28574363 + 43046721 z. -/
def route1625 : Chain :=
  ⟨⟨6414736978, 9663676416⟩, 30, [], 30⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6414736978 9663676416 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 5568869 (mod 8388608): B = 6415337170 (mod 9663676416), clock 30, endpoint 257193326 + 387420489 z. -/
def route1626 : Chain :=
  ⟨⟨6415337170, 9663676416⟩, 30, [], 30⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6415337170 9663676416 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 5568925 (mod 8388608): B = 6415401682 (mod 9663676416), clock 30, endpoint 28577324 + 43046721 z. -/
def route1627 : Chain :=
  ⟨⟨6415401682, 9663676416⟩, 30, [], 30⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6415401682 9663676416 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 5568976 (mod 8388608): B = 6415460434 (mod 9663676416), clock 30, endpoint 257198267 + 387420489 z. -/
def route1628 : Chain :=
  ⟨⟨6415460434, 9663676416⟩, 30, [], 30⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6415460434 9663676416 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 5569159 (mod 8388608): B = 6415671250 (mod 9663676416), clock 30, endpoint 2314860464 + 3486784401 z. -/
def route1629 : Chain :=
  ⟨⟨6415671250, 9663676416⟩, 30, [], 30⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6415671250 9663676416 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 5569767 (mod 8388608): B = 6416371666 (mod 9663676416), clock 30, endpoint 2315113184 + 3486784401 z. -/
def route1630 : Chain :=
  ⟨⟨6416371666, 9663676416⟩, 30, [], 30⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6416371666 9663676416 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 5569807 (mod 8388608): B = 6416417746 (mod 9663676416), clock 30, endpoint 85745549 + 129140163 z. -/
def route1631 : Chain :=
  ⟨⟨6416417746, 9663676416⟩, 30, [], 30⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6416417746 9663676416 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 5570308 (mod 8388608): B = 6416994898 (mod 9663676416), clock 30, endpoint 85753262 + 129140163 z. -/
def route1632 : Chain :=
  ⟨⟨6416994898, 9663676416⟩, 30, [], 30⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6416994898 9663676416 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 5570351 (mod 8388608): B = 6417044434 (mod 9663676416), clock 30, endpoint 257261771 + 387420489 z. -/
def route1633 : Chain :=
  ⟨⟨6417044434, 9663676416⟩, 30, [], 30⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6417044434 9663676416 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 5570542 (mod 8388608): B = 6417264466 (mod 9663676416), clock 30, endpoint 257270591 + 387420489 z. -/
def route1634 : Chain :=
  ⟨⟨6417264466, 9663676416⟩, 30, [], 30⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6417264466 9663676416 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 5570546 (mod 8388608): B = 6417269074 (mod 9663676416), clock 30, endpoint 771812327 + 1162261467 z. -/
def route1635 : Chain :=
  ⟨⟨6417269074, 9663676416⟩, 30, [], 30⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6417269074 9663676416 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 5570742 (mod 8388608): B = 6417494866 (mod 9663676416), clock 30, endpoint 28586648 + 43046721 z. -/
def route1636 : Chain :=
  ⟨⟨6417494866, 9663676416⟩, 30, [], 30⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6417494866 9663676416 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 5571074 (mod 8388608): B = 6417877330 (mod 9663676416), clock 30, endpoint 257295161 + 387420489 z. -/
def route1637 : Chain :=
  ⟨⟨6417877330, 9663676416⟩, 30, [], 30⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6417877330 9663676416 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 5571416 (mod 8388608): B = 6418271314 (mod 9663676416), clock 30, endpoint 257310956 + 387420489 z. -/
def route1638 : Chain :=
  ⟨⟨6418271314, 9663676416⟩, 30, [], 30⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6418271314 9663676416 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 5571438 (mod 8388608): B = 6418296658 (mod 9663676416), clock 30, endpoint 771935915 + 1162261467 z. -/
def route1639 : Chain :=
  ⟨⟨6418296658, 9663676416⟩, 30, [], 30⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6418296658 9663676416 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 5572199 (mod 8388608): B = 6419173330 (mod 9663676416), clock 30, endpoint 6948372179 + 10460353203 z. -/
def route1640 : Chain :=
  ⟨⟨6419173330, 9663676416⟩, 30, [], 30⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6419173330 9663676416 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 5572345 (mod 8388608): B = 6419341522 (mod 9663676416), clock 30, endpoint 28594874 + 43046721 z. -/
def route1641 : Chain :=
  ⟨⟨6419341522, 9663676416⟩, 30, [], 30⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6419341522 9663676416 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 5573240 (mod 8388608): B = 6420372562 (mod 9663676416), clock 30, endpoint 257395196 + 387420489 z. -/
def route1642 : Chain :=
  ⟨⟨6420372562, 9663676416⟩, 30, [], 30⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6420372562 9663676416 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 5573989 (mod 8388608): B = 6421235410 (mod 9663676416), clock 30, endpoint 772289363 + 1162261467 z. -/
def route1643 : Chain :=
  ⟨⟨6421235410, 9663676416⟩, 30, [], 30⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6421235410 9663676416 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 5574055 (mod 8388608): B = 6421311442 (mod 9663676416), clock 30, endpoint 772298507 + 1162261467 z. -/
def route1644 : Chain :=
  ⟨⟨6421311442, 9663676416⟩, 30, [], 30⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6421311442 9663676416 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 5574990 (mod 8388608): B = 6422388562 (mod 9663676416), clock 30, endpoint 772428053 + 1162261467 z. -/
def route1645 : Chain :=
  ⟨⟨6422388562, 9663676416⟩, 30, [], 30⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6422388562 9663676416 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 5575087 (mod 8388608): B = 6422500306 (mod 9663676416), clock 30, endpoint 257480498 + 387420489 z. -/
def route1646 : Chain :=
  ⟨⟨6422500306, 9663676416⟩, 30, [], 30⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6422500306 9663676416 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 5575256 (mod 8388608): B = 6422694994 (mod 9663676416), clock 30, endpoint 772464908 + 1162261467 z. -/
def route1647 : Chain :=
  ⟨⟨6422694994, 9663676416⟩, 30, [], 30⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6422694994 9663676416 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 5575466 (mod 8388608): B = 6422936914 (mod 9663676416), clock 30, endpoint 2317482011 + 3486784401 z. -/
def route1648 : Chain :=
  ⟨⟨6422936914, 9663676416⟩, 30, [], 30⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6422936914 9663676416 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 5575498 (mod 8388608): B = 6422973778 (mod 9663676416), clock 30, endpoint 2317495313 + 3486784401 z. -/
def route1649 : Chain :=
  ⟨⟨6422973778, 9663676416⟩, 30, [], 30⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6422973778 9663676416 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 5575582 (mod 8388608): B = 6423070546 (mod 9663676416), clock 30, endpoint 772510076 + 1162261467 z. -/
def route1650 : Chain :=
  ⟨⟨6423070546, 9663676416⟩, 30, [], 30⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6423070546 9663676416 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 5575918 (mod 8388608): B = 6423457618 (mod 9663676416), clock 30, endpoint 85839626 + 129140163 z. -/
def route1651 : Chain :=
  ⟨⟨6423457618, 9663676416⟩, 30, [], 30⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6423457618 9663676416 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 5576362 (mod 8388608): B = 6423969106 (mod 9663676416), clock 30, endpoint 2317854440 + 3486784401 z. -/
def route1652 : Chain :=
  ⟨⟨6423969106, 9663676416⟩, 30, [], 30⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6423969106 9663676416 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 5576918 (mod 8388608): B = 6424609618 (mod 9663676416), clock 30, endpoint 772695182 + 1162261467 z. -/
def route1653 : Chain :=
  ⟨⟨6424609618, 9663676416⟩, 30, [], 30⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6424609618 9663676416 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 5577081 (mod 8388608): B = 6424797394 (mod 9663676416), clock 30, endpoint 3179909 + 4782969 z. -/
def route1654 : Chain :=
  ⟨⟨6424797394, 9663676416⟩, 30, [], 30⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6424797394 9663676416 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 5577432 (mod 8388608): B = 6425201746 (mod 9663676416), clock 30, endpoint 2318299193 + 3486784401 z. -/
def route1655 : Chain :=
  ⟨⟨6425201746, 9663676416⟩, 30, [], 30⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6425201746 9663676416 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 5577854 (mod 8388608): B = 6425687890 (mod 9663676416), clock 30, endpoint 2318474603 + 3486784401 z. -/
def route1656 : Chain :=
  ⟨⟨6425687890, 9663676416⟩, 30, [], 30⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6425687890 9663676416 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 5577861 (mod 8388608): B = 6425695954 (mod 9663676416), clock 30, endpoint 257608613 + 387420489 z. -/
def route1657 : Chain :=
  ⟨⟨6425695954, 9663676416⟩, 30, [], 30⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6425695954 9663676416 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 5577970 (mod 8388608): B = 6425821522 (mod 9663676416), clock 30, endpoint 85871216 + 129140163 z. -/
def route1658 : Chain :=
  ⟨⟨6425821522, 9663676416⟩, 30, [], 30⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6425821522 9663676416 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 5578279 (mod 8388608): B = 6426177490 (mod 9663676416), clock 30, endpoint 257627918 + 387420489 z. -/
def route1659 : Chain :=
  ⟨⟨6426177490, 9663676416⟩, 30, [], 30⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6426177490 9663676416 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 5578393 (mod 8388608): B = 6426308818 (mod 9663676416), clock 30, endpoint 257633183 + 387420489 z. -/
def route1660 : Chain :=
  ⟨⟨6426308818, 9663676416⟩, 30, [], 30⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6426308818 9663676416 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 5578501 (mod 8388608): B = 6426433234 (mod 9663676416), clock 30, endpoint 28626464 + 43046721 z. -/
def route1661 : Chain :=
  ⟨⟨6426433234, 9663676416⟩, 30, [], 30⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6426433234 9663676416 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 5579089 (mod 8388608): B = 6427110610 (mod 9663676416), clock 30, endpoint 772995980 + 1162261467 z. -/
def route1662 : Chain :=
  ⟨⟨6427110610, 9663676416⟩, 30, [], 30⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6427110610 9663676416 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 5579123 (mod 8388608): B = 6427149778 (mod 9663676416), clock 30, endpoint 257666897 + 387420489 z. -/
def route1663 : Chain :=
  ⟨⟨6427149778, 9663676416⟩, 30, [], 30⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6427149778 9663676416 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 5579171 (mod 8388608): B = 6427205074 (mod 9663676416), clock 30, endpoint 28629902 + 43046721 z. -/
def route1664 : Chain :=
  ⟨⟨6427205074, 9663676416⟩, 30, [], 30⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6427205074 9663676416 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 5579285 (mod 8388608): B = 6427336402 (mod 9663676416), clock 30, endpoint 28630487 + 43046721 z. -/
def route1665 : Chain :=
  ⟨⟨6427336402, 9663676416⟩, 30, [], 30⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6427336402 9663676416 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 5579378 (mod 8388608): B = 6427443538 (mod 9663676416), clock 30, endpoint 773036021 + 1162261467 z. -/
def route1666 : Chain :=
  ⟨⟨6427443538, 9663676416⟩, 30, [], 30⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6427443538 9663676416 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 5579503 (mod 8388608): B = 6427587538 (mod 9663676416), clock 30, endpoint 257684447 + 387420489 z. -/
def route1667 : Chain :=
  ⟨⟨6427587538, 9663676416⟩, 30, [], 30⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6427587538 9663676416 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 5579627 (mod 8388608): B = 6427730386 (mod 9663676416), clock 30, endpoint 28632242 + 43046721 z. -/
def route1668 : Chain :=
  ⟨⟨6427730386, 9663676416⟩, 30, [], 30⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6427730386 9663676416 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 5579758 (mod 8388608): B = 6427881298 (mod 9663676416), clock 30, endpoint 773088671 + 1162261467 z. -/
def route1669 : Chain :=
  ⟨⟨6427881298, 9663676416⟩, 30, [], 30⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6427881298 9663676416 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 5579761 (mod 8388608): B = 6427884754 (mod 9663676416), clock 30, endpoint 257696363 + 387420489 z. -/
def route1670 : Chain :=
  ⟨⟨6427884754, 9663676416⟩, 30, [], 30⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6427884754 9663676416 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 5579921 (mod 8388608): B = 6428069074 (mod 9663676416), clock 30, endpoint 257703752 + 387420489 z. -/
def route1671 : Chain :=
  ⟨⟨6428069074, 9663676416⟩, 30, [], 30⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6428069074 9663676416 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 5579989 (mod 8388608): B = 6428147410 (mod 9663676416), clock 30, endpoint 257706893 + 387420489 z. -/
def route1672 : Chain :=
  ⟨⟨6428147410, 9663676416⟩, 30, [], 30⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6428147410 9663676416 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 5580115 (mod 8388608): B = 6428292562 (mod 9663676416), clock 30, endpoint 773138135 + 1162261467 z. -/
def route1673 : Chain :=
  ⟨⟨6428292562, 9663676416⟩, 30, [], 30⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6428292562 9663676416 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 5580180 (mod 8388608): B = 6428367442 (mod 9663676416), clock 30, endpoint 2319441419 + 3486784401 z. -/
def route1674 : Chain :=
  ⟨⟨6428367442, 9663676416⟩, 30, [], 30⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6428367442 9663676416 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 5580214 (mod 8388608): B = 6428406610 (mod 9663676416), clock 30, endpoint 773151851 + 1162261467 z. -/
def route1675 : Chain :=
  ⟨⟨6428406610, 9663676416⟩, 30, [], 30⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6428406610 9663676416 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 5580404 (mod 8388608): B = 6428625490 (mod 9663676416), clock 30, endpoint 773178176 + 1162261467 z. -/
def route1676 : Chain :=
  ⟨⟨6428625490, 9663676416⟩, 30, [], 30⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6428625490 9663676416 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 5580632 (mod 8388608): B = 6428888146 (mod 9663676416), clock 30, endpoint 773209766 + 1162261467 z. -/
def route1677 : Chain :=
  ⟨⟨6428888146, 9663676416⟩, 30, [], 30⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6428888146 9663676416 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 5580984 (mod 8388608): B = 6429293650 (mod 9663676416), clock 30, endpoint 2319775607 + 3486784401 z. -/
def route1678 : Chain :=
  ⟨⟨6429293650, 9663676416⟩, 30, [], 30⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6429293650 9663676416 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 5581046 (mod 8388608): B = 6429365074 (mod 9663676416), clock 30, endpoint 257755709 + 387420489 z. -/
def route1679 : Chain :=
  ⟨⟨6429365074, 9663676416⟩, 30, [], 30⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6429365074 9663676416 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 5581230 (mod 8388608): B = 6429577042 (mod 9663676416), clock 30, endpoint 773292620 + 1162261467 z. -/
def route1680 : Chain :=
  ⟨⟨6429577042, 9663676416⟩, 30, [], 30⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6429577042 9663676416 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 5581701 (mod 8388608): B = 6430119634 (mod 9663676416), clock 30, endpoint 85928654 + 129140163 z. -/
def route1681 : Chain :=
  ⟨⟨6430119634, 9663676416⟩, 30, [], 30⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6430119634 9663676416 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 5582034 (mod 8388608): B = 6430503250 (mod 9663676416), clock 30, endpoint 257801339 + 387420489 z. -/
def route1682 : Chain :=
  ⟨⟨6430503250, 9663676416⟩, 30, [], 30⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6430503250 9663676416 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 5582277 (mod 8388608): B = 6430783186 (mod 9663676416), clock 30, endpoint 257812562 + 387420489 z. -/
def route1683 : Chain :=
  ⟨⟨6430783186, 9663676416⟩, 30, [], 30⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6430783186 9663676416 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 5582727 (mod 8388608): B = 6431301586 (mod 9663676416), clock 30, endpoint 85944449 + 129140163 z. -/
def route1684 : Chain :=
  ⟨⟨6431301586, 9663676416⟩, 30, [], 30⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6431301586 9663676416 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 5582897 (mod 8388608): B = 6431497426 (mod 9663676416), clock 30, endpoint 773523587 + 1162261467 z. -/
def route1685 : Chain :=
  ⟨⟨6431497426, 9663676416⟩, 30, [], 30⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6431497426 9663676416 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 5583269 (mod 8388608): B = 6431925970 (mod 9663676416), clock 30, endpoint 773575130 + 1162261467 z. -/
def route1686 : Chain :=
  ⟨⟨6431925970, 9663676416⟩, 30, [], 30⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6431925970 9663676416 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 5583327 (mod 8388608): B = 6431992786 (mod 9663676416), clock 30, endpoint 773583164 + 1162261467 z. -/
def route1687 : Chain :=
  ⟨⟨6431992786, 9663676416⟩, 30, [], 30⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6431992786 9663676416 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 5583511 (mod 8388608): B = 6432204754 (mod 9663676416), clock 30, endpoint 85956518 + 129140163 z. -/
def route1688 : Chain :=
  ⟨⟨6432204754, 9663676416⟩, 30, [], 30⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6432204754 9663676416 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 5584302 (mod 8388608): B = 6433115986 (mod 9663676416), clock 30, endpoint 2321154758 + 3486784401 z. -/
def route1689 : Chain :=
  ⟨⟨6433115986, 9663676416⟩, 30, [], 30⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6433115986 9663676416 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 5584641 (mod 8388608): B = 6433506514 (mod 9663676416), clock 30, endpoint 257921741 + 387420489 z. -/
def route1690 : Chain :=
  ⟨⟨6433506514, 9663676416⟩, 30, [], 30⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6433506514 9663676416 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 5584822 (mod 8388608): B = 6433715026 (mod 9663676416), clock 30, endpoint 257930102 + 387420489 z. -/
def route1691 : Chain :=
  ⟨⟨6433715026, 9663676416⟩, 30, [], 30⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6433715026 9663676416 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 5584917 (mod 8388608): B = 6433824466 (mod 9663676416), clock 30, endpoint 85978163 + 129140163 z. -/
def route1692 : Chain :=
  ⟨⟨6433824466, 9663676416⟩, 30, [], 30⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6433824466 9663676416 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 5585031 (mod 8388608): B = 6433955794 (mod 9663676416), clock 30, endpoint 85979918 + 129140163 z. -/
def route1693 : Chain :=
  ⟨⟨6433955794, 9663676416⟩, 30, [], 30⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6433955794 9663676416 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 5585043 (mod 8388608): B = 6433969618 (mod 9663676416), clock 30, endpoint 257940308 + 387420489 z. -/
def route1694 : Chain :=
  ⟨⟨6433969618, 9663676416⟩, 30, [], 30⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6433969618 9663676416 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 5585651 (mod 8388608): B = 6434670034 (mod 9663676416), clock 30, endpoint 773905160 + 1162261467 z. -/
def route1695 : Chain :=
  ⟨⟨6434670034, 9663676416⟩, 30, [], 30⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6434670034 9663676416 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 5585874 (mod 8388608): B = 6434926930 (mod 9663676416), clock 30, endpoint 773936057 + 1162261467 z. -/
def route1696 : Chain :=
  ⟨⟨6434926930, 9663676416⟩, 30, [], 30⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6434926930 9663676416 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 5586378 (mod 8388608): B = 6435507538 (mod 9663676416), clock 30, endpoint 774005888 + 1162261467 z. -/
def route1697 : Chain :=
  ⟨⟨6435507538, 9663676416⟩, 30, [], 30⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6435507538 9663676416 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 5586594 (mod 8388608): B = 6435756370 (mod 9663676416), clock 30, endpoint 258011939 + 387420489 z. -/
def route1698 : Chain :=
  ⟨⟨6435756370, 9663676416⟩, 30, [], 30⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6435756370 9663676416 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 5586792 (mod 8388608): B = 6435984466 (mod 9663676416), clock 30, endpoint 258021083 + 387420489 z. -/
def route1699 : Chain :=
  ⟨⟨6435984466, 9663676416⟩, 30, [], 30⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6435984466 9663676416 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 5586809 (mod 8388608): B = 6436004050 (mod 9663676416), clock 30, endpoint 28669097 + 43046721 z. -/
def route1700 : Chain :=
  ⟨⟨6436004050, 9663676416⟩, 30, [], 30⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6436004050 9663676416 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 5586951 (mod 8388608): B = 6436167634 (mod 9663676416), clock 30, endpoint 2322255833 + 3486784401 z. -/
def route1701 : Chain :=
  ⟨⟨6436167634, 9663676416⟩, 30, [], 30⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6436167634 9663676416 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 5587176 (mod 8388608): B = 6436426834 (mod 9663676416), clock 30, endpoint 774116453 + 1162261467 z. -/
def route1702 : Chain :=
  ⟨⟨6436426834, 9663676416⟩, 30, [], 30⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6436426834 9663676416 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 5587210 (mod 8388608): B = 6436466002 (mod 9663676416), clock 30, endpoint 258040388 + 387420489 z. -/
def route1703 : Chain :=
  ⟨⟨6436466002, 9663676416⟩, 30, [], 30⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6436466002 9663676416 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 5587286 (mod 8388608): B = 6436553554 (mod 9663676416), clock 30, endpoint 258043898 + 387420489 z. -/
def route1704 : Chain :=
  ⟨⟨6436553554, 9663676416⟩, 30, [], 30⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6436553554 9663676416 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 5587539 (mod 8388608): B = 6436845010 (mod 9663676416), clock 30, endpoint 86018528 + 129140163 z. -/
def route1705 : Chain :=
  ⟨⟨6436845010, 9663676416⟩, 30, [], 30⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6436845010 9663676416 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 5587807 (mod 8388608): B = 6437153746 (mod 9663676416), clock 30, endpoint 774203879 + 1162261467 z. -/
def route1706 : Chain :=
  ⟨⟨6437153746, 9663676416⟩, 30, [], 30⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6437153746 9663676416 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 5587879 (mod 8388608): B = 6437236690 (mod 9663676416), clock 30, endpoint 2322641567 + 3486784401 z. -/
def route1707 : Chain :=
  ⟨⟨6437236690, 9663676416⟩, 30, [], 30⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6437236690 9663676416 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 5588088 (mod 8388608): B = 6437477458 (mod 9663676416), clock 30, endpoint 774242813 + 1162261467 z. -/
def route1708 : Chain :=
  ⟨⟨6437477458, 9663676416⟩, 30, [], 30⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6437477458 9663676416 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 5588339 (mod 8388608): B = 6437766610 (mod 9663676416), clock 30, endpoint 774277589 + 1162261467 z. -/
def route1709 : Chain :=
  ⟨⟨6437766610, 9663676416⟩, 30, [], 30⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6437766610 9663676416 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 5588647 (mod 8388608): B = 6438121426 (mod 9663676416), clock 30, endpoint 2322960788 + 3486784401 z. -/
def route1710 : Chain :=
  ⟨⟨6438121426, 9663676416⟩, 30, [], 30⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6438121426 9663676416 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 5588907 (mod 8388608): B = 6438420946 (mod 9663676416), clock 30, endpoint 86039588 + 129140163 z. -/
def route1711 : Chain :=
  ⟨⟨6438420946, 9663676416⟩, 30, [], 30⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6438420946 9663676416 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 5588947 (mod 8388608): B = 6438467026 (mod 9663676416), clock 30, endpoint 774361829 + 1162261467 z. -/
def route1712 : Chain :=
  ⟨⟨6438467026, 9663676416⟩, 30, [], 30⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6438467026 9663676416 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 5588951 (mod 8388608): B = 6438471634 (mod 9663676416), clock 30, endpoint 2323087148 + 3486784401 z. -/
def route1713 : Chain :=
  ⟨⟨6438471634, 9663676416⟩, 30, [], 30⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6438471634 9663676416 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 5589431 (mod 8388608): B = 6439024594 (mod 9663676416), clock 30, endpoint 774428888 + 1162261467 z. -/
def route1714 : Chain :=
  ⟨⟨6439024594, 9663676416⟩, 30, [], 30⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6439024594 9663676416 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 5589573 (mod 8388608): B = 6439188178 (mod 9663676416), clock 30, endpoint 28683281 + 43046721 z. -/
def route1715 : Chain :=
  ⟨⟨6439188178, 9663676416⟩, 30, [], 30⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6439188178 9663676416 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 5590108 (mod 8388608): B = 6439804498 (mod 9663676416), clock 30, endpoint 28686026 + 43046721 z. -/
def route1716 : Chain :=
  ⟨⟨6439804498, 9663676416⟩, 30, [], 30⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6439804498 9663676416 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 5590928 (mod 8388608): B = 6440749138 (mod 9663676416), clock 30, endpoint 86070701 + 129140163 z. -/
def route1717 : Chain :=
  ⟨⟨6440749138, 9663676416⟩, 30, [], 30⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6440749138 9663676416 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 5590959 (mod 8388608): B = 6440784850 (mod 9663676416), clock 30, endpoint 86071178 + 129140163 z. -/
def route1718 : Chain :=
  ⟨⟨6440784850, 9663676416⟩, 30, [], 30⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6440784850 9663676416 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 5591178 (mod 8388608): B = 6441037138 (mod 9663676416), clock 30, endpoint 20916115346 + 31381059609 z. -/
def route1719 : Chain :=
  ⟨⟨6441037138, 9663676416⟩, 30, [], 30⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6441037138 9663676416 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 5591450 (mod 8388608): B = 6441350482 (mod 9663676416), clock 30, endpoint 2324125874 + 3486784401 z. -/
def route1720 : Chain :=
  ⟨⟨6441350482, 9663676416⟩, 30, [], 30⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6441350482 9663676416 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 5591463 (mod 8388608): B = 6441365458 (mod 9663676416), clock 30, endpoint 6972393836 + 10460353203 z. -/
def route1721 : Chain :=
  ⟨⟨6441365458, 9663676416⟩, 30, [], 30⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6441365458 9663676416 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 5591470 (mod 8388608): B = 6441373522 (mod 9663676416), clock 30, endpoint 774711398 + 1162261467 z. -/
def route1722 : Chain :=
  ⟨⟨6441373522, 9663676416⟩, 30, [], 30⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6441373522 9663676416 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 5591582 (mod 8388608): B = 6441502546 (mod 9663676416), clock 30, endpoint 774726914 + 1162261467 z. -/
def route1723 : Chain :=
  ⟨⟨6441502546, 9663676416⟩, 30, [], 30⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6441502546 9663676416 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 5591640 (mod 8388608): B = 6441569362 (mod 9663676416), clock 30, endpoint 2324204849 + 3486784401 z. -/
def route1724 : Chain :=
  ⟨⟨6441569362, 9663676416⟩, 30, [], 30⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6441569362 9663676416 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 5591786 (mod 8388608): B = 6441737554 (mod 9663676416), clock 30, endpoint 2324265536 + 3486784401 z. -/
def route1725 : Chain :=
  ⟨⟨6441737554, 9663676416⟩, 30, [], 30⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6441737554 9663676416 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 5592206 (mod 8388608): B = 6442221394 (mod 9663676416), clock 30, endpoint 86090375 + 129140163 z. -/
def route1726 : Chain :=
  ⟨⟨6442221394, 9663676416⟩, 30, [], 30⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6442221394 9663676416 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 5592434 (mod 8388608): B = 6442484050 (mod 9663676416), clock 30, endpoint 86093885 + 129140163 z. -/
def route1727 : Chain :=
  ⟨⟨6442484050, 9663676416⟩, 30, [], 30⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6442484050 9663676416 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 5592645 (mod 8388608): B = 6442727122 (mod 9663676416), clock 30, endpoint 86097134 + 129140163 z. -/
def route1728 : Chain :=
  ⟨⟨6442727122, 9663676416⟩, 30, [], 30⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6442727122 9663676416 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 5593880 (mod 8388608): B = 6444149842 (mod 9663676416), clock 30, endpoint 775045307 + 1162261467 z. -/
def route1729 : Chain :=
  ⟨⟨6444149842, 9663676416⟩, 30, [], 30⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6444149842 9663676416 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 5594567 (mod 8388608): B = 6444941266 (mod 9663676416), clock 30, endpoint 258380165 + 387420489 z. -/
def route1730 : Chain :=
  ⟨⟨6444941266, 9663676416⟩, 30, [], 30⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6444941266 9663676416 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 5594705 (mod 8388608): B = 6445100242 (mod 9663676416), clock 30, endpoint 775159613 + 1162261467 z. -/
def route1731 : Chain :=
  ⟨⟨6445100242, 9663676416⟩, 30, [], 30⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6445100242 9663676416 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 5594795 (mod 8388608): B = 6445203922 (mod 9663676416), clock 30, endpoint 258390695 + 387420489 z. -/
def route1732 : Chain :=
  ⟨⟨6445203922, 9663676416⟩, 30, [], 30⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6445203922 9663676416 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 5594942 (mod 8388608): B = 6445373266 (mod 9663676416), clock 30, endpoint 86132495 + 129140163 z. -/
def route1733 : Chain :=
  ⟨⟨6445373266, 9663676416⟩, 30, [], 30⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6445373266 9663676416 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 5595143 (mod 8388608): B = 6445604818 (mod 9663676416), clock 30, endpoint 2325660896 + 3486784401 z. -/
def route1734 : Chain :=
  ⟨⟨6445604818, 9663676416⟩, 30, [], 30⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6445604818 9663676416 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 5595377 (mod 8388608): B = 6445874386 (mod 9663676416), clock 30, endpoint 775252721 + 1162261467 z. -/
def route1735 : Chain :=
  ⟨⟨6445874386, 9663676416⟩, 30, [], 30⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6445874386 9663676416 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 5595947 (mod 8388608): B = 6446531026 (mod 9663676416), clock 30, endpoint 775331696 + 1162261467 z. -/
def route1736 : Chain :=
  ⟨⟨6446531026, 9663676416⟩, 30, [], 30⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6446531026 9663676416 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 5595966 (mod 8388608): B = 6446552914 (mod 9663676416), clock 30, endpoint 2326002986 + 3486784401 z. -/
def route1737 : Chain :=
  ⟨⟨6446552914, 9663676416⟩, 30, [], 30⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6446552914 9663676416 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 5596049 (mod 8388608): B = 6446648530 (mod 9663676416), clock 30, endpoint 258448610 + 387420489 z. -/
def route1738 : Chain :=
  ⟨⟨6446648530, 9663676416⟩, 30, [], 30⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6446648530 9663676416 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 5596165 (mod 8388608): B = 6446782162 (mod 9663676416), clock 30, endpoint 86151323 + 129140163 z. -/
def route1739 : Chain :=
  ⟨⟨6446782162, 9663676416⟩, 30, [], 30⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6446782162 9663676416 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 5596517 (mod 8388608): B = 6447187666 (mod 9663676416), clock 30, endpoint 775410671 + 1162261467 z. -/
def route1740 : Chain :=
  ⟨⟨6447187666, 9663676416⟩, 30, [], 30⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6447187666 9663676416 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 5596627 (mod 8388608): B = 6447314386 (mod 9663676416), clock 30, endpoint 258475304 + 387420489 z. -/
def route1741 : Chain :=
  ⟨⟨6447314386, 9663676416⟩, 30, [], 30⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6447314386 9663676416 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 5596878 (mod 8388608): B = 6447603538 (mod 9663676416), clock 30, endpoint 258486896 + 387420489 z. -/
def route1742 : Chain :=
  ⟨⟨6447603538, 9663676416⟩, 30, [], 30⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6447603538 9663676416 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 5596920 (mod 8388608): B = 6447651922 (mod 9663676416), clock 30, endpoint 775466507 + 1162261467 z. -/
def route1743 : Chain :=
  ⟨⟨6447651922, 9663676416⟩, 30, [], 30⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6447651922 9663676416 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 5597007 (mod 8388608): B = 6447752146 (mod 9663676416), clock 30, endpoint 258492854 + 387420489 z. -/
def route1744 : Chain :=
  ⟨⟨6447752146, 9663676416⟩, 30, [], 30⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6447752146 9663676416 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 5597311 (mod 8388608): B = 6448102354 (mod 9663676416), clock 30, endpoint 258506894 + 387420489 z. -/
def route1745 : Chain :=
  ⟨⟨6448102354, 9663676416⟩, 30, [], 30⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6448102354 9663676416 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 5597528 (mod 8388608): B = 6448352338 (mod 9663676416), clock 30, endpoint 775550747 + 1162261467 z. -/
def route1746 : Chain :=
  ⟨⟨6448352338, 9663676416⟩, 30, [], 30⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6448352338 9663676416 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 5597709 (mod 8388608): B = 6448560850 (mod 9663676416), clock 30, endpoint 86175092 + 129140163 z. -/
def route1747 : Chain :=
  ⟨⟨6448560850, 9663676416⟩, 30, [], 30⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6448560850 9663676416 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 5598659 (mod 8388608): B = 6449655250 (mod 9663676416), clock 30, endpoint 86189717 + 129140163 z. -/
def route1748 : Chain :=
  ⟨⟨6449655250, 9663676416⟩, 30, [], 30⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6449655250 9663676416 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 5598759 (mod 8388608): B = 6449770450 (mod 9663676416), clock 30, endpoint 775721306 + 1162261467 z. -/
def route1749 : Chain :=
  ⟨⟨6449770450, 9663676416⟩, 30, [], 30⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6449770450 9663676416 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 5598811 (mod 8388608): B = 6449830354 (mod 9663676416), clock 30, endpoint 86192057 + 129140163 z. -/
def route1750 : Chain :=
  ⟨⟨6449830354, 9663676416⟩, 30, [], 30⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6449830354 9663676416 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 5599443 (mod 8388608): B = 6450558418 (mod 9663676416), clock 30, endpoint 775816076 + 1162261467 z. -/
def route1751 : Chain :=
  ⟨⟨6450558418, 9663676416⟩, 30, [], 30⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6450558418 9663676416 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 5599495 (mod 8388608): B = 6450618322 (mod 9663676416), clock 30, endpoint 86202587 + 129140163 z. -/
def route1752 : Chain :=
  ⟨⟨6450618322, 9663676416⟩, 30, [], 30⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6450618322 9663676416 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 5599571 (mod 8388608): B = 6450705874 (mod 9663676416), clock 30, endpoint 86203757 + 129140163 z. -/
def route1753 : Chain :=
  ⟨⟨6450705874, 9663676416⟩, 30, [], 30⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6450705874 9663676416 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 5599685 (mod 8388608): B = 6450837202 (mod 9663676416), clock 30, endpoint 86205512 + 129140163 z. -/
def route1754 : Chain :=
  ⟨⟨6450837202, 9663676416⟩, 30, [], 30⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6450837202 9663676416 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 5599867 (mod 8388608): B = 6451046866 (mod 9663676416), clock 30, endpoint 9578702 + 14348907 z. -/
def route1755 : Chain :=
  ⟨⟨6451046866, 9663676416⟩, 30, [], 30⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6451046866 9663676416 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 5600179 (mod 8388608): B = 6451406290 (mod 9663676416), clock 30, endpoint 86213117 + 129140163 z. -/
def route1756 : Chain :=
  ⟨⟨6451406290, 9663676416⟩, 30, [], 30⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6451406290 9663676416 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 5600469 (mod 8388608): B = 6451740370 (mod 9663676416), clock 30, endpoint 775958231 + 1162261467 z. -/
def route1757 : Chain :=
  ⟨⟨6451740370, 9663676416⟩, 30, [], 30⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6451740370 9663676416 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 5600611 (mod 8388608): B = 6451903954 (mod 9663676416), clock 30, endpoint 86219768 + 129140163 z. -/
def route1758 : Chain :=
  ⟨⟨6451903954, 9663676416⟩, 30, [], 30⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6451903954 9663676416 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 5600982 (mod 8388608): B = 6452331346 (mod 9663676416), clock 30, endpoint 258676436 + 387420489 z. -/
def route1759 : Chain :=
  ⟨⟨6452331346, 9663676416⟩, 30, [], 30⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6452331346 9663676416 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 5601431 (mod 8388608): B = 6452848594 (mod 9663676416), clock 30, endpoint 2328274550 + 3486784401 z. -/
def route1760 : Chain :=
  ⟨⟨6452848594, 9663676416⟩, 30, [], 30⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6452848594 9663676416 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 5601509 (mod 8388608): B = 6452938450 (mod 9663676416), clock 30, endpoint 86233592 + 129140163 z. -/
def route1761 : Chain :=
  ⟨⟨6452938450, 9663676416⟩, 30, [], 30⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6452938450 9663676416 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 5601957 (mod 8388608): B = 6453454546 (mod 9663676416), clock 30, endpoint 28746830 + 43046721 z. -/
def route1762 : Chain :=
  ⟨⟨6453454546, 9663676416⟩, 30, [], 30⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6453454546 9663676416 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 5602434 (mod 8388608): B = 6454004050 (mod 9663676416), clock 30, endpoint 258743495 + 387420489 z. -/
def route1763 : Chain :=
  ⟨⟨6454004050, 9663676416⟩, 30, [], 30⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6454004050 9663676416 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 5602624 (mod 8388608): B = 6454222930 (mod 9663676416), clock 30, endpoint 258752270 + 387420489 z. -/
def route1764 : Chain :=
  ⟨⟨6454222930, 9663676416⟩, 30, [], 30⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6454222930 9663676416 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 5602654 (mod 8388608): B = 6454257490 (mod 9663676416), clock 30, endpoint 258753656 + 387420489 z. -/
def route1765 : Chain :=
  ⟨⟨6454257490, 9663676416⟩, 30, [], 30⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6454257490 9663676416 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 5602666 (mod 8388608): B = 6454271314 (mod 9663676416), clock 30, endpoint 776262629 + 1162261467 z. -/
def route1766 : Chain :=
  ⟨⟨6454271314, 9663676416⟩, 30, [], 30⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6454271314 9663676416 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 5602783 (mod 8388608): B = 6454406098 (mod 9663676416), clock 30, endpoint 2328836516 + 3486784401 z. -/
def route1767 : Chain :=
  ⟨⟨6454406098, 9663676416⟩, 30, [], 30⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6454406098 9663676416 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 5602920 (mod 8388608): B = 6454563922 (mod 9663676416), clock 30, endpoint 258765941 + 387420489 z. -/
def route1768 : Chain :=
  ⟨⟨6454563922, 9663676416⟩, 30, [], 30⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6454563922 9663676416 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 5603992 (mod 8388608): B = 6455798866 (mod 9663676416), clock 30, endpoint 258815450 + 387420489 z. -/
def route1769 : Chain :=
  ⟨⟨6455798866, 9663676416⟩, 30, [], 30⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6455798866 9663676416 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 5604014 (mod 8388608): B = 6455824210 (mod 9663676416), clock 30, endpoint 776449397 + 1162261467 z. -/
def route1770 : Chain :=
  ⟨⟨6455824210, 9663676416⟩, 30, [], 30⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6455824210 9663676416 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 5604490 (mod 8388608): B = 6456372562 (mod 9663676416), clock 30, endpoint 776515349 + 1162261467 z. -/
def route1771 : Chain :=
  ⟨⟨6456372562, 9663676416⟩, 30, [], 30⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6456372562 9663676416 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 5604536 (mod 8388608): B = 6456425554 (mod 9663676416), clock 30, endpoint 776521721 + 1162261467 z. -/
def route1772 : Chain :=
  ⟨⟨6456425554, 9663676416⟩, 30, [], 30⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6456425554 9663676416 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 5604562 (mod 8388608): B = 6456455506 (mod 9663676416), clock 30, endpoint 258841775 + 387420489 z. -/
def route1773 : Chain :=
  ⟨⟨6456455506, 9663676416⟩, 30, [], 30⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6456455506 9663676416 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 5605174 (mod 8388608): B = 6457160530 (mod 9663676416), clock 30, endpoint 776610119 + 1162261467 z. -/
def route1774 : Chain :=
  ⟨⟨6457160530, 9663676416⟩, 30, [], 30⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6457160530 9663676416 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 5605423 (mod 8388608): B = 6457447378 (mod 9663676416), clock 30, endpoint 86293847 + 129140163 z. -/
def route1775 : Chain :=
  ⟨⟨6457447378, 9663676416⟩, 30, [], 30⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6457447378 9663676416 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 5605765 (mod 8388608): B = 6457841362 (mod 9663676416), clock 30, endpoint 86299112 + 129140163 z. -/
def route1776 : Chain :=
  ⟨⟨6457841362, 9663676416⟩, 30, [], 30⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6457841362 9663676416 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 5606670 (mod 8388608): B = 6458883922 (mod 9663676416), clock 30, endpoint 86313044 + 129140163 z. -/
def route1777 : Chain :=
  ⟨⟨6458883922, 9663676416⟩, 30, [], 30⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6458883922 9663676416 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 5606677 (mod 8388608): B = 6458891986 (mod 9663676416), clock 30, endpoint 86313152 + 129140163 z. -/
def route1778 : Chain :=
  ⟨⟨6458891986, 9663676416⟩, 30, [], 30⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6458891986 9663676416 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 5606751 (mod 8388608): B = 6458977234 (mod 9663676416), clock 30, endpoint 258942872 + 387420489 z. -/
def route1779 : Chain :=
  ⟨⟨6458977234, 9663676416⟩, 30, [], 30⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6458977234 9663676416 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 5606806 (mod 8388608): B = 6459040594 (mod 9663676416), clock 30, endpoint 776836235 + 1162261467 z. -/
def route1780 : Chain :=
  ⟨⟨6459040594, 9663676416⟩, 30, [], 30⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6459040594 9663676416 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 5607815 (mod 8388608): B = 6460202962 (mod 9663676416), clock 30, endpoint 2330928110 + 3486784401 z. -/
def route1781 : Chain :=
  ⟨⟨6460202962, 9663676416⟩, 30, [], 30⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6460202962 9663676416 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 5607966 (mod 8388608): B = 6460376914 (mod 9663676416), clock 30, endpoint 2330990867 + 3486784401 z. -/
def route1782 : Chain :=
  ⟨⟨6460376914, 9663676416⟩, 30, [], 30⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6460376914 9663676416 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 5608074 (mod 8388608): B = 6460501330 (mod 9663676416), clock 30, endpoint 2331035759 + 3486784401 z. -/
def route1783 : Chain :=
  ⟨⟨6460501330, 9663676416⟩, 30, [], 30⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6460501330 9663676416 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 5608555 (mod 8388608): B = 6461055442 (mod 9663676416), clock 30, endpoint 28780688 + 43046721 z. -/
def route1784 : Chain :=
  ⟨⟨6461055442, 9663676416⟩, 30, [], 30⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6461055442 9663676416 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 5608786 (mod 8388608): B = 6461321554 (mod 9663676416), clock 30, endpoint 2331331706 + 3486784401 z. -/
def route1785 : Chain :=
  ⟨⟨6461321554, 9663676416⟩, 30, [], 30⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6461321554 9663676416 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 5609575 (mod 8388608): B = 6462230482 (mod 9663676416), clock 30, endpoint 6994978985 + 10460353203 z. -/
def route1786 : Chain :=
  ⟨⟨6462230482, 9663676416⟩, 30, [], 30⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6462230482 9663676416 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 5610095 (mod 8388608): B = 6462829522 (mod 9663676416), clock 30, endpoint 259097312 + 387420489 z. -/
def route1787 : Chain :=
  ⟨⟨6462829522, 9663676416⟩, 30, [], 30⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6462829522 9663676416 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 5610597 (mod 8388608): B = 6463407826 (mod 9663676416), clock 30, endpoint 259120496 + 387420489 z. -/
def route1788 : Chain :=
  ⟨⟨6463407826, 9663676416⟩, 30, [], 30⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6463407826 9663676416 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 5611135 (mod 8388608): B = 6464027602 (mod 9663676416), clock 30, endpoint 259145345 + 387420489 z. -/
def route1789 : Chain :=
  ⟨⟨6464027602, 9663676416⟩, 30, [], 30⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6464027602 9663676416 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 5611156 (mod 8388608): B = 6464051794 (mod 9663676416), clock 30, endpoint 777438938 + 1162261467 z. -/
def route1790 : Chain :=
  ⟨⟨6464051794, 9663676416⟩, 30, [], 30⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6464051794 9663676416 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 5611167 (mod 8388608): B = 6464064466 (mod 9663676416), clock 30, endpoint 259146821 + 387420489 z. -/
def route1791 : Chain :=
  ⟨⟨6464064466, 9663676416⟩, 30, [], 30⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6464064466 9663676416 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 5611243 (mod 8388608): B = 6464152018 (mod 9663676416), clock 30, endpoint 259150331 + 387420489 z. -/
def route1792 : Chain :=
  ⟨⟨6464152018, 9663676416⟩, 30, [], 30⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6464152018 9663676416 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 5611313 (mod 8388608): B = 6464232658 (mod 9663676416), clock 30, endpoint 86384522 + 129140163 z. -/
def route1793 : Chain :=
  ⟨⟨6464232658, 9663676416⟩, 30, [], 30⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6464232658 9663676416 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 5611653 (mod 8388608): B = 6464624338 (mod 9663676416), clock 30, endpoint 259169267 + 387420489 z. -/
def route1794 : Chain :=
  ⟨⟨6464624338, 9663676416⟩, 30, [], 30⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6464624338 9663676416 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 5611769 (mod 8388608): B = 6464757970 (mod 9663676416), clock 30, endpoint 86391542 + 129140163 z. -/
def route1795 : Chain :=
  ⟨⟨6464757970, 9663676416⟩, 30, [], 30⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6464757970 9663676416 :=
  path (face J) hinv route1795 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth23L
