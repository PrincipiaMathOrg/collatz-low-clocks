import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 23 K: 1796 of 32315 merged classes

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

namespace CollatzConjecture.UnifiedMergedRow1Depth23K
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 4664824 (mod 8388608): B = 5373877330 (mod 9663676416), clock 30, endpoint 5816901620 + 10460353203 z. -/
def route0 : Chain :=
  ⟨⟨5373877330, 9663676416⟩, 30, [], 30⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5373877330 9663676416 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 4665177 (mod 8388608): B = 5374283986 (mod 9663676416), clock 30, endpoint 1939113938 + 3486784401 z. -/
def route1 : Chain :=
  ⟨⟨5374283986, 9663676416⟩, 30, [], 30⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5374283986 9663676416 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 4665242 (mod 8388608): B = 5374358866 (mod 9663676416), clock 30, endpoint 646380317 + 1162261467 z. -/
def route2 : Chain :=
  ⟨⟨5374358866, 9663676416⟩, 30, [], 30⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5374358866 9663676416 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 4665268 (mod 8388608): B = 5374388818 (mod 9663676416), clock 30, endpoint 215461307 + 387420489 z. -/
def route3 : Chain :=
  ⟨⟨5374388818, 9663676416⟩, 30, [], 30⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5374388818 9663676416 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 4665409 (mod 8388608): B = 5374551250 (mod 9663676416), clock 30, endpoint 646403456 + 1162261467 z. -/
def route4 : Chain :=
  ⟨⟨5374551250, 9663676416⟩, 30, [], 30⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5374551250 9663676416 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 4665907 (mod 8388608): B = 5375124946 (mod 9663676416), clock 30, endpoint 1939417364 + 3486784401 z. -/
def route5 : Chain :=
  ⟨⟨5375124946, 9663676416⟩, 30, [], 30⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5375124946 9663676416 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 4666744 (mod 8388608): B = 5376089170 (mod 9663676416), clock 30, endpoint 71843159 + 129140163 z. -/
def route6 : Chain :=
  ⟨⟨5376089170, 9663676416⟩, 30, [], 30⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5376089170 9663676416 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 4668164 (mod 8388608): B = 5377725010 (mod 9663676416), clock 30, endpoint 215595056 + 387420489 z. -/
def route7 : Chain :=
  ⟨⟨5377725010, 9663676416⟩, 30, [], 30⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5377725010 9663676416 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 4668552 (mod 8388608): B = 5378171986 (mod 9663676416), clock 30, endpoint 1940516777 + 3486784401 z. -/
def route8 : Chain :=
  ⟨⟨5378171986, 9663676416⟩, 30, [], 30⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5378171986 9663676416 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 4668554 (mod 8388608): B = 5378174290 (mod 9663676416), clock 30, endpoint 71871023 + 129140163 z. -/
def route9 : Chain :=
  ⟨⟨5378174290, 9663676416⟩, 30, [], 30⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5378174290 9663676416 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 4668654 (mod 8388608): B = 5378289490 (mod 9663676416), clock 30, endpoint 646853060 + 1162261467 z. -/
def route10 : Chain :=
  ⟨⟨5378289490, 9663676416⟩, 30, [], 30⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5378289490 9663676416 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 4669098 (mod 8388608): B = 5378800978 (mod 9663676416), clock 30, endpoint 646914575 + 1162261467 z. -/
def route11 : Chain :=
  ⟨⟨5378800978, 9663676416⟩, 30, [], 30⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5378800978 9663676416 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 4670117 (mod 8388608): B = 5379974866 (mod 9663676416), clock 30, endpoint 215685254 + 387420489 z. -/
def route12 : Chain :=
  ⟨⟨5379974866, 9663676416⟩, 30, [], 30⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5379974866 9663676416 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 4670149 (mod 8388608): B = 5380011730 (mod 9663676416), clock 30, endpoint 23965193 + 43046721 z. -/
def route13 : Chain :=
  ⟨⟨5380011730, 9663676416⟩, 30, [], 30⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5380011730 9663676416 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 4670264 (mod 8388608): B = 5380144210 (mod 9663676416), clock 30, endpoint 71897348 + 129140163 z. -/
def route14 : Chain :=
  ⟨⟨5380144210, 9663676416⟩, 30, [], 30⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5380144210 9663676416 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 4670512 (mod 8388608): B = 5380429906 (mod 9663676416), clock 30, endpoint 23967056 + 43046721 z. -/
def route15 : Chain :=
  ⟨⟨5380429906, 9663676416⟩, 30, [], 30⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5380429906 9663676416 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 4671069 (mod 8388608): B = 5381071570 (mod 9663676416), clock 30, endpoint 71909741 + 129140163 z. -/
def route16 : Chain :=
  ⟨⟨5381071570, 9663676416⟩, 30, [], 30⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5381071570 9663676416 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 4671917 (mod 8388608): B = 5382048466 (mod 9663676416), clock 30, endpoint 215768387 + 387420489 z. -/
def route17 : Chain :=
  ⟨⟨5382048466, 9663676416⟩, 30, [], 30⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5382048466 9663676416 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 4672105 (mod 8388608): B = 5382265042 (mod 9663676416), clock 30, endpoint 647331203 + 1162261467 z. -/
def route18 : Chain :=
  ⟨⟨5382265042, 9663676416⟩, 30, [], 30⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5382265042 9663676416 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 4672291 (mod 8388608): B = 5382479314 (mod 9663676416), clock 30, endpoint 215785658 + 387420489 z. -/
def route19 : Chain :=
  ⟨⟨5382479314, 9663676416⟩, 30, [], 30⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5382479314 9663676416 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 4672926 (mod 8388608): B = 5383210834 (mod 9663676416), clock 30, endpoint 647444954 + 1162261467 z. -/
def route20 : Chain :=
  ⟨⟨5383210834, 9663676416⟩, 30, [], 30⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5383210834 9663676416 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 4672999 (mod 8388608): B = 5383294930 (mod 9663676416), clock 30, endpoint 23979818 + 43046721 z. -/
def route21 : Chain :=
  ⟨⟨5383294930, 9663676416⟩, 30, [], 30⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5383294930 9663676416 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 4673203 (mod 8388608): B = 5383529938 (mod 9663676416), clock 30, endpoint 215827778 + 387420489 z. -/
def route22 : Chain :=
  ⟨⟨5383529938, 9663676416⟩, 30, [], 30⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5383529938 9663676416 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 4673307 (mod 8388608): B = 5383649746 (mod 9663676416), clock 30, endpoint 215832581 + 387420489 z. -/
def route23 : Chain :=
  ⟨⟨5383649746, 9663676416⟩, 30, [], 30⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5383649746 9663676416 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 4673534 (mod 8388608): B = 5383911250 (mod 9663676416), clock 30, endpoint 647529194 + 1162261467 z. -/
def route24 : Chain :=
  ⟨⟨5383911250, 9663676416⟩, 30, [], 30⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5383911250 9663676416 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 4673583 (mod 8388608): B = 5383967698 (mod 9663676416), clock 30, endpoint 215845328 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨5383967698, 9663676416⟩, 30, [], 30⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5383967698 9663676416 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 4673887 (mod 8388608): B = 5384317906 (mod 9663676416), clock 30, endpoint 215859368 + 387420489 z. -/
def route26 : Chain :=
  ⟨⟨5384317906, 9663676416⟩, 30, [], 30⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5384317906 9663676416 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 4674142 (mod 8388608): B = 5384611666 (mod 9663676416), clock 30, endpoint 647613434 + 1162261467 z. -/
def route27 : Chain :=
  ⟨⟨5384611666, 9663676416⟩, 30, [], 30⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5384611666 9663676416 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 4675202 (mod 8388608): B = 5385832786 (mod 9663676416), clock 30, endpoint 215920100 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨5385832786, 9663676416⟩, 30, [], 30⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5385832786 9663676416 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 4675423 (mod 8388608): B = 5386087378 (mod 9663676416), clock 30, endpoint 17490354806 + 31381059609 z. -/
def route29 : Chain :=
  ⟨⟨5386087378, 9663676416⟩, 30, [], 30⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5386087378 9663676416 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 4676185 (mod 8388608): B = 5386965202 (mod 9663676416), clock 30, endpoint 71988500 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨5386965202, 9663676416⟩, 30, [], 30⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5386965202 9663676416 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 4676205 (mod 8388608): B = 5386988242 (mod 9663676416), clock 30, endpoint 23996270 + 43046721 z. -/
def route31 : Chain :=
  ⟨⟨5386988242, 9663676416⟩, 30, [], 30⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5386988242 9663676416 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 4676399 (mod 8388608): B = 5387211730 (mod 9663676416), clock 30, endpoint 647926148 + 1162261467 z. -/
def route32 : Chain :=
  ⟨⟨5387211730, 9663676416⟩, 30, [], 30⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5387211730 9663676416 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 4676997 (mod 8388608): B = 5387900626 (mod 9663676416), clock 30, endpoint 72001001 + 129140163 z. -/
def route33 : Chain :=
  ⟨⟨5387900626, 9663676416⟩, 30, [], 30⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5387900626 9663676416 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 4677021 (mod 8388608): B = 5387928274 (mod 9663676416), clock 30, endpoint 72001370 + 129140163 z. -/
def route34 : Chain :=
  ⟨⟨5387928274, 9663676416⟩, 30, [], 30⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5387928274 9663676416 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 4677477 (mod 8388608): B = 5388453586 (mod 9663676416), clock 30, endpoint 72008390 + 129140163 z. -/
def route35 : Chain :=
  ⟨⟨5388453586, 9663676416⟩, 30, [], 30⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5388453586 9663676416 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 4677909 (mod 8388608): B = 5388951250 (mod 9663676416), clock 30, endpoint 72015041 + 129140163 z. -/
def route36 : Chain :=
  ⟨⟨5388951250, 9663676416⟩, 30, [], 30⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5388951250 9663676416 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 4678515 (mod 8388608): B = 5389649362 (mod 9663676416), clock 30, endpoint 216073109 + 387420489 z. -/
def route37 : Chain :=
  ⟨⟨5389649362, 9663676416⟩, 30, [], 30⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5389649362 9663676416 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 4678763 (mod 8388608): B = 5389935058 (mod 9663676416), clock 30, endpoint 648253685 + 1162261467 z. -/
def route38 : Chain :=
  ⟨⟨5389935058, 9663676416⟩, 30, [], 30⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5389935058 9663676416 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 4679094 (mod 8388608): B = 5390316370 (mod 9663676416), clock 30, endpoint 1944898634 + 3486784401 z. -/
def route39 : Chain :=
  ⟨⟨5390316370, 9663676416⟩, 30, [], 30⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5390316370 9663676416 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 4679118 (mod 8388608): B = 5390344018 (mod 9663676416), clock 30, endpoint 648302870 + 1162261467 z. -/
def route40 : Chain :=
  ⟨⟨5390344018, 9663676416⟩, 30, [], 30⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5390344018 9663676416 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 4679166 (mod 8388608): B = 5390399314 (mod 9663676416), clock 30, endpoint 648309521 + 1162261467 z. -/
def route41 : Chain :=
  ⟨⟨5390399314, 9663676416⟩, 30, [], 30⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5390399314 9663676416 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 4679187 (mod 8388608): B = 5390423506 (mod 9663676416), clock 30, endpoint 72034715 + 129140163 z. -/
def route42 : Chain :=
  ⟨⟨5390423506, 9663676416⟩, 30, [], 30⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5390423506 9663676416 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 4679301 (mod 8388608): B = 5390554834 (mod 9663676416), clock 30, endpoint 72036470 + 129140163 z. -/
def route43 : Chain :=
  ⟨⟨5390554834, 9663676416⟩, 30, [], 30⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5390554834 9663676416 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 4679534 (mod 8388608): B = 5390823250 (mod 9663676416), clock 30, endpoint 216120170 + 387420489 z. -/
def route44 : Chain :=
  ⟨⟨5390823250, 9663676416⟩, 30, [], 30⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5390823250 9663676416 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 4679944 (mod 8388608): B = 5391295570 (mod 9663676416), clock 30, endpoint 648417314 + 1162261467 z. -/
def route45 : Chain :=
  ⟨⟨5391295570, 9663676416⟩, 30, [], 30⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5391295570 9663676416 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 4679998 (mod 8388608): B = 5391357778 (mod 9663676416), clock 30, endpoint 216141599 + 387420489 z. -/
def route46 : Chain :=
  ⟨⟨5391357778, 9663676416⟩, 30, [], 30⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5391357778 9663676416 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 4680149 (mod 8388608): B = 5391531730 (mod 9663676416), clock 30, endpoint 648445718 + 1162261467 z. -/
def route47 : Chain :=
  ⟨⟨5391531730, 9663676416⟩, 30, [], 30⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5391531730 9663676416 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 4680530 (mod 8388608): B = 5391970642 (mod 9663676416), clock 30, endpoint 216166169 + 387420489 z. -/
def route48 : Chain :=
  ⟨⟨5391970642, 9663676416⟩, 30, [], 30⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5391970642 9663676416 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 4680671 (mod 8388608): B = 5392133074 (mod 9663676416), clock 30, endpoint 648518042 + 1162261467 z. -/
def route49 : Chain :=
  ⟨⟨5392133074, 9663676416⟩, 30, [], 30⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5392133074 9663676416 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 4680758 (mod 8388608): B = 5392233298 (mod 9663676416), clock 30, endpoint 216176699 + 387420489 z. -/
def route50 : Chain :=
  ⟨⟨5392233298, 9663676416⟩, 30, [], 30⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5392233298 9663676416 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 4681127 (mod 8388608): B = 5392658386 (mod 9663676416), clock 30, endpoint 648581222 + 1162261467 z. -/
def route51 : Chain :=
  ⟨⟨5392658386, 9663676416⟩, 30, [], 30⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5392658386 9663676416 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 4681343 (mod 8388608): B = 5392907218 (mod 9663676416), clock 30, endpoint 72067907 + 129140163 z. -/
def route52 : Chain :=
  ⟨⟨5392907218, 9663676416⟩, 30, [], 30⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5392907218 9663676416 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 4681583 (mod 8388608): B = 5393183698 (mod 9663676416), clock 30, endpoint 648644402 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨5393183698, 9663676416⟩, 30, [], 30⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5393183698 9663676416 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 4681687 (mod 8388608): B = 5393303506 (mod 9663676416), clock 30, endpoint 648658811 + 1162261467 z. -/
def route54 : Chain :=
  ⟨⟨5393303506, 9663676416⟩, 30, [], 30⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5393303506 9663676416 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 4682225 (mod 8388608): B = 5393923282 (mod 9663676416), clock 30, endpoint 216244451 + 387420489 z. -/
def route55 : Chain :=
  ⟨⟨5393923282, 9663676416⟩, 30, [], 30⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5393923282 9663676416 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 4682423 (mod 8388608): B = 5394151378 (mod 9663676416), clock 30, endpoint 1946282357 + 3486784401 z. -/
def route56 : Chain :=
  ⟨⟨5394151378, 9663676416⟩, 30, [], 30⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5394151378 9663676416 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 4682647 (mod 8388608): B = 5394409426 (mod 9663676416), clock 30, endpoint 648791822 + 1162261467 z. -/
def route57 : Chain :=
  ⟨⟨5394409426, 9663676416⟩, 30, [], 30⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5394409426 9663676416 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 4682922 (mod 8388608): B = 5394726226 (mod 9663676416), clock 30, endpoint 1946489768 + 3486784401 z. -/
def route58 : Chain :=
  ⟨⟨5394726226, 9663676416⟩, 30, [], 30⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5394726226 9663676416 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 4683056 (mod 8388608): B = 5394880594 (mod 9663676416), clock 30, endpoint 72094277 + 129140163 z. -/
def route59 : Chain :=
  ⟨⟨5394880594, 9663676416⟩, 30, [], 30⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5394880594 9663676416 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 4683202 (mod 8388608): B = 5395048786 (mod 9663676416), clock 30, endpoint 648868718 + 1162261467 z. -/
def route60 : Chain :=
  ⟨⟨5395048786, 9663676416⟩, 30, [], 30⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5395048786 9663676416 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 4684072 (mod 8388608): B = 5396051026 (mod 9663676416), clock 30, endpoint 216329753 + 387420489 z. -/
def route61 : Chain :=
  ⟨⟨5396051026, 9663676416⟩, 30, [], 30⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5396051026 9663676416 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 4684614 (mod 8388608): B = 5396675410 (mod 9663676416), clock 30, endpoint 72118262 + 129140163 z. -/
def route62 : Chain :=
  ⟨⟨5396675410, 9663676416⟩, 30, [], 30⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5396675410 9663676416 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 4684847 (mod 8388608): B = 5396943826 (mod 9663676416), clock 30, endpoint 216365546 + 387420489 z. -/
def route63 : Chain :=
  ⟨⟨5396943826, 9663676416⟩, 30, [], 30⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5396943826 9663676416 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 4684906 (mod 8388608): B = 5397011794 (mod 9663676416), clock 30, endpoint 1947314432 + 3486784401 z. -/
def route64 : Chain :=
  ⟨⟨5397011794, 9663676416⟩, 30, [], 30⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5397011794 9663676416 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 4685918 (mod 8388608): B = 5398177618 (mod 9663676416), clock 30, endpoint 216415010 + 387420489 z. -/
def route65 : Chain :=
  ⟨⟨5398177618, 9663676416⟩, 30, [], 30⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5398177618 9663676416 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 4686070 (mod 8388608): B = 5398352722 (mod 9663676416), clock 30, endpoint 649266086 + 1162261467 z. -/
def route66 : Chain :=
  ⟨⟨5398352722, 9663676416⟩, 30, [], 30⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5398352722 9663676416 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 4686474 (mod 8388608): B = 5398818130 (mod 9663676416), clock 30, endpoint 1947966185 + 3486784401 z. -/
def route67 : Chain :=
  ⟨⟨5398818130, 9663676416⟩, 30, [], 30⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5398818130 9663676416 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 4687046 (mod 8388608): B = 5399477074 (mod 9663676416), clock 30, endpoint 72155702 + 129140163 z. -/
def route68 : Chain :=
  ⟨⟨5399477074, 9663676416⟩, 30, [], 30⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5399477074 9663676416 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 4687215 (mod 8388608): B = 5399671762 (mod 9663676416), clock 30, endpoint 5844822563 + 10460353203 z. -/
def route69 : Chain :=
  ⟨⟨5399671762, 9663676416⟩, 30, [], 30⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5399671762 9663676416 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 4687449 (mod 8388608): B = 5399941330 (mod 9663676416), clock 30, endpoint 24053969 + 43046721 z. -/
def route70 : Chain :=
  ⟨⟨5399941330, 9663676416⟩, 30, [], 30⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5399941330 9663676416 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 4687531 (mod 8388608): B = 5400035794 (mod 9663676416), clock 30, endpoint 649468511 + 1162261467 z. -/
def route71 : Chain :=
  ⟨⟨5400035794, 9663676416⟩, 30, [], 30⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5400035794 9663676416 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 4687583 (mod 8388608): B = 5400095698 (mod 9663676416), clock 30, endpoint 216491906 + 387420489 z. -/
def route72 : Chain :=
  ⟨⟨5400095698, 9663676416⟩, 30, [], 30⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5400095698 9663676416 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 4687781 (mod 8388608): B = 5400323794 (mod 9663676416), clock 30, endpoint 216501050 + 387420489 z. -/
def route73 : Chain :=
  ⟨⟨5400323794, 9663676416⟩, 30, [], 30⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5400323794 9663676416 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 4688085 (mod 8388608): B = 5400674002 (mod 9663676416), clock 30, endpoint 216515090 + 387420489 z. -/
def route74 : Chain :=
  ⟨⟨5400674002, 9663676416⟩, 30, [], 30⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5400674002 9663676416 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 4688101 (mod 8388608): B = 5400692434 (mod 9663676416), clock 30, endpoint 649547486 + 1162261467 z. -/
def route75 : Chain :=
  ⟨⟨5400692434, 9663676416⟩, 30, [], 30⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5400692434 9663676416 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 4688133 (mod 8388608): B = 5400729298 (mod 9663676416), clock 30, endpoint 24057479 + 43046721 z. -/
def route76 : Chain :=
  ⟨⟨5400729298, 9663676416⟩, 30, [], 30⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5400729298 9663676416 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 4688530 (mod 8388608): B = 5401186642 (mod 9663676416), clock 30, endpoint 649606925 + 1162261467 z. -/
def route77 : Chain :=
  ⟨⟨5401186642, 9663676416⟩, 30, [], 30⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5401186642 9663676416 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 4688647 (mod 8388608): B = 5401321426 (mod 9663676416), clock 30, endpoint 216541046 + 387420489 z. -/
def route78 : Chain :=
  ⟨⟨5401321426, 9663676416⟩, 30, [], 30⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5401321426 9663676416 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 4688786 (mod 8388608): B = 5401481554 (mod 9663676416), clock 30, endpoint 649642394 + 1162261467 z. -/
def route79 : Chain :=
  ⟨⟨5401481554, 9663676416⟩, 30, [], 30⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5401481554 9663676416 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 4688959 (mod 8388608): B = 5401680850 (mod 9663676416), clock 30, endpoint 216555455 + 387420489 z. -/
def route80 : Chain :=
  ⟨⟨5401680850, 9663676416⟩, 30, [], 30⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5401680850 9663676416 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 4689191 (mod 8388608): B = 5401948114 (mod 9663676416), clock 30, endpoint 649698509 + 1162261467 z. -/
def route81 : Chain :=
  ⟨⟨5401948114, 9663676416⟩, 30, [], 30⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5401948114 9663676416 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 4689294 (mod 8388608): B = 5402066770 (mod 9663676416), clock 30, endpoint 1949138336 + 3486784401 z. -/
def route82 : Chain :=
  ⟨⟨5402066770, 9663676416⟩, 30, [], 30⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5402066770 9663676416 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 4689338 (mod 8388608): B = 5402117458 (mod 9663676416), clock 30, endpoint 1949156624 + 3486784401 z. -/
def route83 : Chain :=
  ⟨⟨5402117458, 9663676416⟩, 30, [], 30⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5402117458 9663676416 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 4689475 (mod 8388608): B = 5402275282 (mod 9663676416), clock 30, endpoint 649737857 + 1162261467 z. -/
def route84 : Chain :=
  ⟨⟨5402275282, 9663676416⟩, 30, [], 30⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5402275282 9663676416 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 4689518 (mod 8388608): B = 5402324818 (mod 9663676416), clock 30, endpoint 649743815 + 1162261467 z. -/
def route85 : Chain :=
  ⟨⟨5402324818, 9663676416⟩, 30, [], 30⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5402324818 9663676416 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 4689647 (mod 8388608): B = 5402473426 (mod 9663676416), clock 30, endpoint 649761689 + 1162261467 z. -/
def route86 : Chain :=
  ⟨⟨5402473426, 9663676416⟩, 30, [], 30⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5402473426 9663676416 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 4689871 (mod 8388608): B = 5402731474 (mod 9663676416), clock 30, endpoint 216597575 + 387420489 z. -/
def route87 : Chain :=
  ⟨⟨5402731474, 9663676416⟩, 30, [], 30⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5402731474 9663676416 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 4690078 (mod 8388608): B = 5402969938 (mod 9663676416), clock 30, endpoint 649821404 + 1162261467 z. -/
def route88 : Chain :=
  ⟨⟨5402969938, 9663676416⟩, 30, [], 30⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5402969938 9663676416 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 4690093 (mod 8388608): B = 5402987218 (mod 9663676416), clock 30, endpoint 72202610 + 129140163 z. -/
def route89 : Chain :=
  ⟨⟨5402987218, 9663676416⟩, 30, [], 30⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5402987218 9663676416 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 4690289 (mod 8388608): B = 5403213010 (mod 9663676416), clock 30, endpoint 216616880 + 387420489 z. -/
def route90 : Chain :=
  ⟨⟨5403213010, 9663676416⟩, 30, [], 30⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5403213010 9663676416 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 4690307 (mod 8388608): B = 5403233746 (mod 9663676416), clock 30, endpoint 72205904 + 129140163 z. -/
def route91 : Chain :=
  ⟨⟨5403233746, 9663676416⟩, 30, [], 30⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5403233746 9663676416 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 4690327 (mod 8388608): B = 5403256786 (mod 9663676416), clock 30, endpoint 216618635 + 387420489 z. -/
def route92 : Chain :=
  ⟨⟨5403256786, 9663676416⟩, 30, [], 30⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5403256786 9663676416 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 4690677 (mod 8388608): B = 5403659986 (mod 9663676416), clock 30, endpoint 72211601 + 129140163 z. -/
def route93 : Chain :=
  ⟨⟨5403659986, 9663676416⟩, 30, [], 30⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5403659986 9663676416 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 4690808 (mod 8388608): B = 5403810898 (mod 9663676416), clock 30, endpoint 72213617 + 129140163 z. -/
def route94 : Chain :=
  ⟨⟨5403810898, 9663676416⟩, 30, [], 30⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5403810898 9663676416 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 4691371 (mod 8388608): B = 5404459474 (mod 9663676416), clock 30, endpoint 72222284 + 129140163 z. -/
def route95 : Chain :=
  ⟨⟨5404459474, 9663676416⟩, 30, [], 30⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5404459474 9663676416 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 4691566 (mod 8388608): B = 5404684114 (mod 9663676416), clock 30, endpoint 216675857 + 387420489 z. -/
def route96 : Chain :=
  ⟨⟨5404684114, 9663676416⟩, 30, [], 30⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5404684114 9663676416 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 4692110 (mod 8388608): B = 5405310802 (mod 9663676416), clock 30, endpoint 5850926480 + 10460353203 z. -/
def route97 : Chain :=
  ⟨⟨5405310802, 9663676416⟩, 30, [], 30⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5405310802 9663676416 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 4692231 (mod 8388608): B = 5405450194 (mod 9663676416), clock 30, endpoint 650119709 + 1162261467 z. -/
def route98 : Chain :=
  ⟨⟨5405450194, 9663676416⟩, 30, [], 30⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5405450194 9663676416 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 4692387 (mod 8388608): B = 5405629906 (mod 9663676416), clock 30, endpoint 72237926 + 129140163 z. -/
def route99 : Chain :=
  ⟨⟨5405629906, 9663676416⟩, 30, [], 30⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5405629906 9663676416 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 4692915 (mod 8388608): B = 5406238162 (mod 9663676416), clock 30, endpoint 650214479 + 1162261467 z. -/
def route100 : Chain :=
  ⟨⟨5406238162, 9663676416⟩, 30, [], 30⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5406238162 9663676416 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 4693618 (mod 8388608): B = 5407048018 (mod 9663676416), clock 30, endpoint 216770627 + 387420489 z. -/
def route101 : Chain :=
  ⟨⟨5407048018, 9663676416⟩, 30, [], 30⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5407048018 9663676416 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 4693651 (mod 8388608): B = 5407086034 (mod 9663676416), clock 30, endpoint 72257384 + 129140163 z. -/
def route102 : Chain :=
  ⟨⟨5407086034, 9663676416⟩, 30, [], 30⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5407086034 9663676416 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 4694318 (mod 8388608): B = 5407854418 (mod 9663676416), clock 30, endpoint 1951226597 + 3486784401 z. -/
def route103 : Chain :=
  ⟨⟨5407854418, 9663676416⟩, 30, [], 30⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5407854418 9663676416 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 4694454 (mod 8388608): B = 5408011090 (mod 9663676416), clock 30, endpoint 216809237 + 387420489 z. -/
def route104 : Chain :=
  ⟨⟨5408011090, 9663676416⟩, 30, [], 30⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5408011090 9663676416 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 4694584 (mod 8388608): B = 5408160850 (mod 9663676416), clock 30, endpoint 1951337162 + 3486784401 z. -/
def route105 : Chain :=
  ⟨⟨5408160850, 9663676416⟩, 30, [], 30⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5408160850 9663676416 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 4694773 (mod 8388608): B = 5408378578 (mod 9663676416), clock 30, endpoint 24091553 + 43046721 z. -/
def route106 : Chain :=
  ⟨⟨5408378578, 9663676416⟩, 30, [], 30⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5408378578 9663676416 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 4694934 (mod 8388608): B = 5408564050 (mod 9663676416), clock 30, endpoint 650494214 + 1162261467 z. -/
def route107 : Chain :=
  ⟨⟨5408564050, 9663676416⟩, 30, [], 30⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5408564050 9663676416 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 4694955 (mod 8388608): B = 5408588242 (mod 9663676416), clock 30, endpoint 650497124 + 1162261467 z. -/
def route108 : Chain :=
  ⟨⟨5408588242, 9663676416⟩, 30, [], 30⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5408588242 9663676416 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 4694998 (mod 8388608): B = 5408637778 (mod 9663676416), clock 30, endpoint 650503082 + 1162261467 z. -/
def route109 : Chain :=
  ⟨⟨5408637778, 9663676416⟩, 30, [], 30⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5408637778 9663676416 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 4695765 (mod 8388608): B = 5409521362 (mod 9663676416), clock 30, endpoint 650609354 + 1162261467 z. -/
def route110 : Chain :=
  ⟨⟨5409521362, 9663676416⟩, 30, [], 30⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5409521362 9663676416 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 4695815 (mod 8388608): B = 5409578962 (mod 9663676416), clock 30, endpoint 1951848839 + 3486784401 z. -/
def route111 : Chain :=
  ⟨⟨5409578962, 9663676416⟩, 30, [], 30⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5409578962 9663676416 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 4695817 (mod 8388608): B = 5409581266 (mod 9663676416), clock 30, endpoint 72290729 + 129140163 z. -/
def route112 : Chain :=
  ⟨⟨5409581266, 9663676416⟩, 30, [], 30⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5409581266 9663676416 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 4695829 (mod 8388608): B = 5409595090 (mod 9663676416), clock 30, endpoint 216872741 + 387420489 z. -/
def route113 : Chain :=
  ⟨⟨5409595090, 9663676416⟩, 30, [], 30⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5409595090 9663676416 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 4695878 (mod 8388608): B = 5409651538 (mod 9663676416), clock 30, endpoint 24097223 + 43046721 z. -/
def route114 : Chain :=
  ⟨⟨5409651538, 9663676416⟩, 30, [], 30⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5409651538 9663676416 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 4696210 (mod 8388608): B = 5410034002 (mod 9663676416), clock 30, endpoint 216890336 + 387420489 z. -/
def route115 : Chain :=
  ⟨⟨5410034002, 9663676416⟩, 30, [], 30⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5410034002 9663676416 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 4696466 (mod 8388608): B = 5410328914 (mod 9663676416), clock 30, endpoint 5856358283 + 10460353203 z. -/
def route116 : Chain :=
  ⟨⟨5410328914, 9663676416⟩, 30, [], 30⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5410328914 9663676416 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 4696590 (mod 8388608): B = 5410471762 (mod 9663676416), clock 30, endpoint 216907886 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨5410471762, 9663676416⟩, 30, [], 30⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5410471762 9663676416 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 4696818 (mod 8388608): B = 5410734418 (mod 9663676416), clock 30, endpoint 216918416 + 387420489 z. -/
def route118 : Chain :=
  ⟨⟨5410734418, 9663676416⟩, 30, [], 30⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5410734418 9663676416 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 4696841 (mod 8388608): B = 5410760914 (mod 9663676416), clock 30, endpoint 1952275304 + 3486784401 z. -/
def route119 : Chain :=
  ⟨⟨5410760914, 9663676416⟩, 30, [], 30⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5410760914 9663676416 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 4696855 (mod 8388608): B = 5410777042 (mod 9663676416), clock 30, endpoint 216920126 + 387420489 z. -/
def route120 : Chain :=
  ⟨⟨5410777042, 9663676416⟩, 30, [], 30⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5410777042 9663676416 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 4696916 (mod 8388608): B = 5410847314 (mod 9663676416), clock 30, endpoint 650768825 + 1162261467 z. -/
def route121 : Chain :=
  ⟨⟨5410847314, 9663676416⟩, 30, [], 30⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5410847314 9663676416 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 4697073 (mod 8388608): B = 5411028178 (mod 9663676416), clock 30, endpoint 650790578 + 1162261467 z. -/
def route122 : Chain :=
  ⟨⟨5411028178, 9663676416⟩, 30, [], 30⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5411028178 9663676416 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 4697415 (mod 8388608): B = 5411422162 (mod 9663676416), clock 30, endpoint 650837963 + 1162261467 z. -/
def route123 : Chain :=
  ⟨⟨5411422162, 9663676416⟩, 30, [], 30⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5411422162 9663676416 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 4698318 (mod 8388608): B = 5412462418 (mod 9663676416), clock 30, endpoint 72329231 + 129140163 z. -/
def route124 : Chain :=
  ⟨⟨5412462418, 9663676416⟩, 30, [], 30⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5412462418 9663676416 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 4698512 (mod 8388608): B = 5412685906 (mod 9663676416), clock 30, endpoint 650989955 + 1162261467 z. -/
def route125 : Chain :=
  ⟨⟨5412685906, 9663676416⟩, 30, [], 30⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5412685906 9663676416 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 4698597 (mod 8388608): B = 5412783826 (mod 9663676416), clock 30, endpoint 1953005195 + 3486784401 z. -/
def route126 : Chain :=
  ⟨⟨5412783826, 9663676416⟩, 30, [], 30⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5412783826 9663676416 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 4699290 (mod 8388608): B = 5413582162 (mod 9663676416), clock 30, endpoint 651097748 + 1162261467 z. -/
def route127 : Chain :=
  ⟨⟨5413582162, 9663676416⟩, 30, [], 30⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5413582162 9663676416 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 4699458 (mod 8388608): B = 5413775698 (mod 9663676416), clock 30, endpoint 72346781 + 129140163 z. -/
def route128 : Chain :=
  ⟨⟨5413775698, 9663676416⟩, 30, [], 30⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5413775698 9663676416 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 4699784 (mod 8388608): B = 5414151250 (mod 9663676416), clock 30, endpoint 651166193 + 1162261467 z. -/
def route129 : Chain :=
  ⟨⟨5414151250, 9663676416⟩, 30, [], 30⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5414151250 9663676416 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 4700520 (mod 8388608): B = 5414999122 (mod 9663676416), clock 30, endpoint 1953804503 + 3486784401 z. -/
def route130 : Chain :=
  ⟨⟨5414999122, 9663676416⟩, 30, [], 30⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5414999122 9663676416 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 4700558 (mod 8388608): B = 5415042898 (mod 9663676416), clock 30, endpoint 1953820298 + 3486784401 z. -/
def route131 : Chain :=
  ⟨⟨5415042898, 9663676416⟩, 30, [], 30⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5415042898 9663676416 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 4700952 (mod 8388608): B = 5415496786 (mod 9663676416), clock 30, endpoint 651328022 + 1162261467 z. -/
def route132 : Chain :=
  ⟨⟨5415496786, 9663676416⟩, 30, [], 30⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5415496786 9663676416 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 4701270 (mod 8388608): B = 5415863122 (mod 9663676416), clock 30, endpoint 1954116245 + 3486784401 z. -/
def route133 : Chain :=
  ⟨⟨5415863122, 9663676416⟩, 30, [], 30⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5415863122 9663676416 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 4701287 (mod 8388608): B = 5415882706 (mod 9663676416), clock 30, endpoint 1954123319 + 3486784401 z. -/
def route134 : Chain :=
  ⟨⟨5415882706, 9663676416⟩, 30, [], 30⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5415882706 9663676416 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 4701384 (mod 8388608): B = 5415994450 (mod 9663676416), clock 30, endpoint 1954163630 + 3486784401 z. -/
def route135 : Chain :=
  ⟨⟨5415994450, 9663676416⟩, 30, [], 30⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5415994450 9663676416 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 4703324 (mod 8388608): B = 5418229330 (mod 9663676416), clock 30, endpoint 217218890 + 387420489 z. -/
def route136 : Chain :=
  ⟨⟨5418229330, 9663676416⟩, 30, [], 30⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5418229330 9663676416 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 4703363 (mod 8388608): B = 5418274258 (mod 9663676416), clock 30, endpoint 651662072 + 1162261467 z. -/
def route137 : Chain :=
  ⟨⟨5418274258, 9663676416⟩, 30, [], 30⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5418274258 9663676416 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 4703795 (mod 8388608): B = 5418771922 (mod 9663676416), clock 30, endpoint 217240643 + 387420489 z. -/
def route138 : Chain :=
  ⟨⟨5418771922, 9663676416⟩, 30, [], 30⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5418771922 9663676416 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 4703955 (mod 8388608): B = 5418956242 (mod 9663676416), clock 30, endpoint 217248032 + 387420489 z. -/
def route139 : Chain :=
  ⟨⟨5418956242, 9663676416⟩, 30, [], 30⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5418956242 9663676416 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 4704111 (mod 8388608): B = 5419135954 (mod 9663676416), clock 30, endpoint 651765710 + 1162261467 z. -/
def route140 : Chain :=
  ⟨⟨5419135954, 9663676416⟩, 30, [], 30⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5419135954 9663676416 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 4704210 (mod 8388608): B = 5419250002 (mod 9663676416), clock 30, endpoint 651779426 + 1162261467 z. -/
def route141 : Chain :=
  ⟨⟨5419250002, 9663676416⟩, 30, [], 30⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5419250002 9663676416 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 4704286 (mod 8388608): B = 5419337554 (mod 9663676416), clock 30, endpoint 651789956 + 1162261467 z. -/
def route142 : Chain :=
  ⟨⟨5419337554, 9663676416⟩, 30, [], 30⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5419337554 9663676416 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 4704601 (mod 8388608): B = 5419700434 (mod 9663676416), clock 30, endpoint 217277867 + 387420489 z. -/
def route143 : Chain :=
  ⟨⟨5419700434, 9663676416⟩, 30, [], 30⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5419700434 9663676416 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 4704791 (mod 8388608): B = 5419919314 (mod 9663676416), clock 30, endpoint 217286642 + 387420489 z. -/
def route144 : Chain :=
  ⟨⟨5419919314, 9663676416⟩, 30, [], 30⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5419919314 9663676416 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 4705239 (mod 8388608): B = 5420435410 (mod 9663676416), clock 30, endpoint 217307333 + 387420489 z. -/
def route145 : Chain :=
  ⟨⟨5420435410, 9663676416⟩, 30, [], 30⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5420435410 9663676416 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 4705240 (mod 8388608): B = 5420436562 (mod 9663676416), clock 30, endpoint 1955766404 + 3486784401 z. -/
def route146 : Chain :=
  ⟨⟨5420436562, 9663676416⟩, 30, [], 30⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5420436562 9663676416 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 4705247 (mod 8388608): B = 5420444626 (mod 9663676416), clock 30, endpoint 217307702 + 387420489 z. -/
def route147 : Chain :=
  ⟨⟨5420444626, 9663676416⟩, 30, [], 30⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5420444626 9663676416 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 4705285 (mod 8388608): B = 5420488402 (mod 9663676416), clock 30, endpoint 217309457 + 387420489 z. -/
def route148 : Chain :=
  ⟨⟨5420488402, 9663676416⟩, 30, [], 30⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5420488402 9663676416 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 4705350 (mod 8388608): B = 5420563282 (mod 9663676416), clock 30, endpoint 651937376 + 1162261467 z. -/
def route149 : Chain :=
  ⟨⟨5420563282, 9663676416⟩, 30, [], 30⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5420563282 9663676416 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 4705726 (mod 8388608): B = 5420996434 (mod 9663676416), clock 30, endpoint 217329824 + 387420489 z. -/
def route150 : Chain :=
  ⟨⟨5420996434, 9663676416⟩, 30, [], 30⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5420996434 9663676416 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 4705741 (mod 8388608): B = 5421013714 (mod 9663676416), clock 30, endpoint 217330517 + 387420489 z. -/
def route151 : Chain :=
  ⟨⟨5421013714, 9663676416⟩, 30, [], 30⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5421013714 9663676416 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 4706117 (mod 8388608): B = 5421446866 (mod 9663676416), clock 30, endpoint 217347887 + 387420489 z. -/
def route152 : Chain :=
  ⟨⟨5421446866, 9663676416⟩, 30, [], 30⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5421446866 9663676416 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 4707312 (mod 8388608): B = 5422823506 (mod 9663676416), clock 30, endpoint 217403072 + 387420489 z. -/
def route153 : Chain :=
  ⟨⟨5422823506, 9663676416⟩, 30, [], 30⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5422823506 9663676416 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 4707887 (mod 8388608): B = 5423485906 (mod 9663676416), clock 30, endpoint 72476543 + 129140163 z. -/
def route154 : Chain :=
  ⟨⟨5423485906, 9663676416⟩, 30, [], 30⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5423485906 9663676416 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 4708082 (mod 8388608): B = 5423710546 (mod 9663676416), clock 30, endpoint 217438634 + 387420489 z. -/
def route155 : Chain :=
  ⟨⟨5423710546, 9663676416⟩, 30, [], 30⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5423710546 9663676416 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 4708519 (mod 8388608): B = 5424213970 (mod 9663676416), clock 30, endpoint 652376450 + 1162261467 z. -/
def route156 : Chain :=
  ⟨⟨5424213970, 9663676416⟩, 30, [], 30⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5424213970 9663676416 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 4708547 (mod 8388608): B = 5424246226 (mod 9663676416), clock 30, endpoint 72486704 + 129140163 z. -/
def route157 : Chain :=
  ⟨⟨5424246226, 9663676416⟩, 30, [], 30⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5424246226 9663676416 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 4708570 (mod 8388608): B = 5424272722 (mod 9663676416), clock 30, endpoint 1957150541 + 3486784401 z. -/
def route158 : Chain :=
  ⟨⟨5424272722, 9663676416⟩, 30, [], 30⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5424272722 9663676416 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 4708593 (mod 8388608): B = 5424299218 (mod 9663676416), clock 30, endpoint 652386701 + 1162261467 z. -/
def route159 : Chain :=
  ⟨⟨5424299218, 9663676416⟩, 30, [], 30⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5424299218 9663676416 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 4708629 (mod 8388608): B = 5424340690 (mod 9663676416), clock 30, endpoint 217463897 + 387420489 z. -/
def route160 : Chain :=
  ⟨⟨5424340690, 9663676416⟩, 30, [], 30⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5424340690 9663676416 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 4708759 (mod 8388608): B = 5424490450 (mod 9663676416), clock 30, endpoint 1957229102 + 3486784401 z. -/
def route161 : Chain :=
  ⟨⟨5424490450, 9663676416⟩, 30, [], 30⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5424490450 9663676416 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 4709141 (mod 8388608): B = 5424930514 (mod 9663676416), clock 30, endpoint 72495848 + 129140163 z. -/
def route162 : Chain :=
  ⟨⟨5424930514, 9663676416⟩, 30, [], 30⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5424930514 9663676416 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 4709331 (mod 8388608): B = 5425149394 (mod 9663676416), clock 30, endpoint 72498773 + 129140163 z. -/
def route163 : Chain :=
  ⟨⟨5425149394, 9663676416⟩, 30, [], 30⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5425149394 9663676416 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 4709647 (mod 8388608): B = 5425513426 (mod 9663676416), clock 30, endpoint 217510913 + 387420489 z. -/
def route164 : Chain :=
  ⟨⟨5425513426, 9663676416⟩, 30, [], 30⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5425513426 9663676416 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 4710167 (mod 8388608): B = 5426112466 (mod 9663676416), clock 30, endpoint 72511643 + 129140163 z. -/
def route165 : Chain :=
  ⟨⟨5426112466, 9663676416⟩, 30, [], 30⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5426112466 9663676416 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 4710233 (mod 8388608): B = 5426188498 (mod 9663676416), clock 30, endpoint 217537976 + 387420489 z. -/
def route166 : Chain :=
  ⟨⟨5426188498, 9663676416⟩, 30, [], 30⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5426188498 9663676416 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 4710522 (mod 8388608): B = 5426521426 (mod 9663676416), clock 30, endpoint 217551323 + 387420489 z. -/
def route167 : Chain :=
  ⟨⟨5426521426, 9663676416⟩, 30, [], 30⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5426521426 9663676416 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 4710635 (mod 8388608): B = 5426651602 (mod 9663676416), clock 30, endpoint 217556543 + 387420489 z. -/
def route168 : Chain :=
  ⟨⟨5426651602, 9663676416⟩, 30, [], 30⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5426651602 9663676416 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 4710826 (mod 8388608): B = 5426871634 (mod 9663676416), clock 30, endpoint 217565363 + 387420489 z. -/
def route169 : Chain :=
  ⟨⟨5426871634, 9663676416⟩, 30, [], 30⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5426871634 9663676416 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 4710830 (mod 8388608): B = 5426876242 (mod 9663676416), clock 30, endpoint 652696643 + 1162261467 z. -/
def route170 : Chain :=
  ⟨⟨5426876242, 9663676416⟩, 30, [], 30⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5426876242 9663676416 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 4711001 (mod 8388608): B = 5427073234 (mod 9663676416), clock 30, endpoint 1958161007 + 3486784401 z. -/
def route171 : Chain :=
  ⟨⟨5427073234, 9663676416⟩, 30, [], 30⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5427073234 9663676416 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 4711662 (mod 8388608): B = 5427834706 (mod 9663676416), clock 30, endpoint 217603973 + 387420489 z. -/
def route172 : Chain :=
  ⟨⟨5427834706, 9663676416⟩, 30, [], 30⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5427834706 9663676416 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 4711678 (mod 8388608): B = 5427853138 (mod 9663676416), clock 30, endpoint 652814135 + 1162261467 z. -/
def route173 : Chain :=
  ⟨⟨5427853138, 9663676416⟩, 30, [], 30⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5427853138 9663676416 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 4711722 (mod 8388608): B = 5427903826 (mod 9663676416), clock 30, endpoint 652820231 + 1162261467 z. -/
def route174 : Chain :=
  ⟨⟨5427903826, 9663676416⟩, 30, [], 30⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5427903826 9663676416 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 4711928 (mod 8388608): B = 5428141138 (mod 9663676416), clock 30, endpoint 217616258 + 387420489 z. -/
def route175 : Chain :=
  ⟨⟨5428141138, 9663676416⟩, 30, [], 30⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5428141138 9663676416 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 4712080 (mod 8388608): B = 5428316242 (mod 9663676416), clock 30, endpoint 217623278 + 387420489 z. -/
def route176 : Chain :=
  ⟨⟨5428316242, 9663676416⟩, 30, [], 30⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5428316242 9663676416 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 4712276 (mod 8388608): B = 5428542034 (mod 9663676416), clock 30, endpoint 652896989 + 1162261467 z. -/
def route177 : Chain :=
  ⟨⟨5428542034, 9663676416⟩, 30, [], 30⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5428542034 9663676416 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 4712498 (mod 8388608): B = 5428797778 (mod 9663676416), clock 30, endpoint 217642583 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨5428797778, 9663676416⟩, 30, [], 30⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5428797778 9663676416 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 4712675 (mod 8388608): B = 5429001682 (mod 9663676416), clock 30, endpoint 72550253 + 129140163 z. -/
def route179 : Chain :=
  ⟨⟨5429001682, 9663676416⟩, 30, [], 30⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5429001682 9663676416 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 4712687 (mod 8388608): B = 5429015506 (mod 9663676416), clock 30, endpoint 217651313 + 387420489 z. -/
def route180 : Chain :=
  ⟨⟨5429015506, 9663676416⟩, 30, [], 30⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5429015506 9663676416 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 4713095 (mod 8388608): B = 5429485522 (mod 9663676416), clock 30, endpoint 653010464 + 1162261467 z. -/
def route181 : Chain :=
  ⟨⟨5429485522, 9663676416⟩, 30, [], 30⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5429485522 9663676416 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 4713558 (mod 8388608): B = 5430018898 (mod 9663676416), clock 30, endpoint 653074613 + 1162261467 z. -/
def route182 : Chain :=
  ⟨⟨5430018898, 9663676416⟩, 30, [], 30⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5430018898 9663676416 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 4713672 (mod 8388608): B = 5430150226 (mod 9663676416), clock 30, endpoint 653090408 + 1162261467 z. -/
def route183 : Chain :=
  ⟨⟨5430150226, 9663676416⟩, 30, [], 30⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5430150226 9663676416 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 4713701 (mod 8388608): B = 5430183634 (mod 9663676416), clock 30, endpoint 72566048 + 129140163 z. -/
def route184 : Chain :=
  ⟨⟨5430183634, 9663676416⟩, 30, [], 30⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5430183634 9663676416 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 4714212 (mod 8388608): B = 5430772306 (mod 9663676416), clock 30, endpoint 653165228 + 1162261467 z. -/
def route185 : Chain :=
  ⟨⟨5430772306, 9663676416⟩, 30, [], 30⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5430772306 9663676416 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 4714254 (mod 8388608): B = 5430820690 (mod 9663676416), clock 30, endpoint 72574562 + 129140163 z. -/
def route186 : Chain :=
  ⟨⟨5430820690, 9663676416⟩, 30, [], 30⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5430820690 9663676416 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 4715176 (mod 8388608): B = 5431882834 (mod 9663676416), clock 30, endpoint 72588755 + 129140163 z. -/
def route187 : Chain :=
  ⟨⟨5431882834, 9663676416⟩, 30, [], 30⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5431882834 9663676416 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 4715350 (mod 8388608): B = 5432083282 (mod 9663676416), clock 30, endpoint 653322899 + 1162261467 z. -/
def route188 : Chain :=
  ⟨⟨5432083282, 9663676416⟩, 30, [], 30⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5432083282 9663676416 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 4715502 (mod 8388608): B = 5432258386 (mod 9663676416), clock 30, endpoint 653343959 + 1162261467 z. -/
def route189 : Chain :=
  ⟨⟨5432258386, 9663676416⟩, 30, [], 30⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5432258386 9663676416 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 4715958 (mod 8388608): B = 5432783698 (mod 9663676416), clock 30, endpoint 653407139 + 1162261467 z. -/
def route190 : Chain :=
  ⟨⟨5432783698, 9663676416⟩, 30, [], 30⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5432783698 9663676416 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 4716352 (mod 8388608): B = 5433237586 (mod 9663676416), clock 30, endpoint 1960385186 + 3486784401 z. -/
def route191 : Chain :=
  ⟨⟨5433237586, 9663676416⟩, 30, [], 30⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5433237586 9663676416 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 4717104 (mod 8388608): B = 5434103890 (mod 9663676416), clock 30, endpoint 217855307 + 387420489 z. -/
def route192 : Chain :=
  ⟨⟨5434103890, 9663676416⟩, 30, [], 30⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5434103890 9663676416 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 4717296 (mod 8388608): B = 5434325074 (mod 9663676416), clock 30, endpoint 24207131 + 43046721 z. -/
def route193 : Chain :=
  ⟨⟨5434325074, 9663676416⟩, 30, [], 30⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5434325074 9663676416 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 4717734 (mod 8388608): B = 5434829650 (mod 9663676416), clock 30, endpoint 653653208 + 1162261467 z. -/
def route194 : Chain :=
  ⟨⟨5434829650, 9663676416⟩, 30, [], 30⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5434829650 9663676416 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 4718163 (mod 8388608): B = 5435323858 (mod 9663676416), clock 30, endpoint 8070527 + 14348907 z. -/
def route195 : Chain :=
  ⟨⟨5435323858, 9663676416⟩, 30, [], 30⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5435323858 9663676416 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 4718320 (mod 8388608): B = 5435504722 (mod 9663676416), clock 30, endpoint 217911467 + 387420489 z. -/
def route196 : Chain :=
  ⟨⟨5435504722, 9663676416⟩, 30, [], 30⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5435504722 9663676416 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 4718480 (mod 8388608): B = 5435689042 (mod 9663676416), clock 30, endpoint 1961269706 + 3486784401 z. -/
def route197 : Chain :=
  ⟨⟨5435689042, 9663676416⟩, 30, [], 30⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5435689042 9663676416 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 4718943 (mod 8388608): B = 5436222418 (mod 9663676416), clock 30, endpoint 217940240 + 387420489 z. -/
def route198 : Chain :=
  ⟨⟨5436222418, 9663676416⟩, 30, [], 30⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5436222418 9663676416 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 4719601 (mod 8388608): B = 5436980434 (mod 9663676416), clock 30, endpoint 653911886 + 1162261467 z. -/
def route199 : Chain :=
  ⟨⟨5436980434, 9663676416⟩, 30, [], 30⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5436980434 9663676416 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 4719923 (mod 8388608): B = 5437351378 (mod 9663676416), clock 30, endpoint 653956499 + 1162261467 z. -/
def route200 : Chain :=
  ⟨⟨5437351378, 9663676416⟩, 30, [], 30⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5437351378 9663676416 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 4720275 (mod 8388608): B = 5437756882 (mod 9663676416), clock 30, endpoint 654005270 + 1162261467 z. -/
def route201 : Chain :=
  ⟨⟨5437756882, 9663676416⟩, 30, [], 30⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5437756882 9663676416 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 4720357 (mod 8388608): B = 5437851346 (mod 9663676416), clock 30, endpoint 218005544 + 387420489 z. -/
def route202 : Chain :=
  ⟨⟨5437851346, 9663676416⟩, 30, [], 30⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5437851346 9663676416 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 4720389 (mod 8388608): B = 5437888210 (mod 9663676416), clock 30, endpoint 72669008 + 129140163 z. -/
def route203 : Chain :=
  ⟨⟨5437888210, 9663676416⟩, 30, [], 30⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5437888210 9663676416 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 4720741 (mod 8388608): B = 5438293714 (mod 9663676416), clock 30, endpoint 654069836 + 1162261467 z. -/
def route204 : Chain :=
  ⟨⟨5438293714, 9663676416⟩, 30, [], 30⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5438293714 9663676416 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 4720878 (mod 8388608): B = 5438451538 (mod 9663676416), clock 30, endpoint 654088817 + 1162261467 z. -/
def route205 : Chain :=
  ⟨⟨5438451538, 9663676416⟩, 30, [], 30⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5438451538 9663676416 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 4721446 (mod 8388608): B = 5439105874 (mod 9663676416), clock 30, endpoint 72685280 + 129140163 z. -/
def route206 : Chain :=
  ⟨⟨5439105874, 9663676416⟩, 30, [], 30⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5439105874 9663676416 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 4721465 (mod 8388608): B = 5439127762 (mod 9663676416), clock 30, endpoint 218056718 + 387420489 z. -/
def route207 : Chain :=
  ⟨⟨5439127762, 9663676416⟩, 30, [], 30⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5439127762 9663676416 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 4721482 (mod 8388608): B = 5439147346 (mod 9663676416), clock 30, endpoint 218057501 + 387420489 z. -/
def route208 : Chain :=
  ⟨⟨5439147346, 9663676416⟩, 30, [], 30⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5439147346 9663676416 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 4721759 (mod 8388608): B = 5439466450 (mod 9663676416), clock 30, endpoint 654210881 + 1162261467 z. -/
def route209 : Chain :=
  ⟨⟨5439466450, 9663676416⟩, 30, [], 30⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5439466450 9663676416 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 4722123 (mod 8388608): B = 5439885778 (mod 9663676416), clock 30, endpoint 72695702 + 129140163 z. -/
def route210 : Chain :=
  ⟨⟨5439885778, 9663676416⟩, 30, [], 30⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5439885778 9663676416 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 4722142 (mod 8388608): B = 5439907666 (mod 9663676416), clock 30, endpoint 218087984 + 387420489 z. -/
def route211 : Chain :=
  ⟨⟨5439907666, 9663676416⟩, 30, [], 30⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5439907666 9663676416 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 4722280 (mod 8388608): B = 5440066642 (mod 9663676416), clock 30, endpoint 218094356 + 387420489 z. -/
def route212 : Chain :=
  ⟨⟨5440066642, 9663676416⟩, 30, [], 30⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5440066642 9663676416 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 4722327 (mod 8388608): B = 5440120786 (mod 9663676416), clock 30, endpoint 72698843 + 129140163 z. -/
def route213 : Chain :=
  ⟨⟨5440120786, 9663676416⟩, 30, [], 30⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5440120786 9663676416 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 4722644 (mod 8388608): B = 5440485970 (mod 9663676416), clock 30, endpoint 654333500 + 1162261467 z. -/
def route214 : Chain :=
  ⟨⟨5440485970, 9663676416⟩, 30, [], 30⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5440485970 9663676416 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 4723546 (mod 8388608): B = 5441525074 (mod 9663676416), clock 30, endpoint 654458474 + 1162261467 z. -/
def route215 : Chain :=
  ⟨⟨5441525074, 9663676416⟩, 30, [], 30⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5441525074 9663676416 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 4723551 (mod 8388608): B = 5441530834 (mod 9663676416), clock 30, endpoint 654459167 + 1162261467 z. -/
def route216 : Chain :=
  ⟨⟨5441530834, 9663676416⟩, 30, [], 30⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5441530834 9663676416 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 4723663 (mod 8388608): B = 5441659858 (mod 9663676416), clock 30, endpoint 218158229 + 387420489 z. -/
def route217 : Chain :=
  ⟨⟨5441659858, 9663676416⟩, 30, [], 30⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5441659858 9663676416 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 4723695 (mod 8388608): B = 5441696722 (mod 9663676416), clock 30, endpoint 72719903 + 129140163 z. -/
def route218 : Chain :=
  ⟨⟨5441696722, 9663676416⟩, 30, [], 30⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5441696722 9663676416 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 4723953 (mod 8388608): B = 5441993938 (mod 9663676416), clock 30, endpoint 654514865 + 1162261467 z. -/
def route219 : Chain :=
  ⟨⟨5441993938, 9663676416⟩, 30, [], 30⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5441993938 9663676416 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 4724037 (mod 8388608): B = 5442090706 (mod 9663676416), clock 30, endpoint 72725168 + 129140163 z. -/
def route220 : Chain :=
  ⟨⟨5442090706, 9663676416⟩, 30, [], 30⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5442090706 9663676416 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 4724643 (mod 8388608): B = 5442788818 (mod 9663676416), clock 30, endpoint 218203490 + 387420489 z. -/
def route221 : Chain :=
  ⟨⟨5442788818, 9663676416⟩, 30, [], 30⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5442788818 9663676416 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 4724859 (mod 8388608): B = 5443037650 (mod 9663676416), clock 30, endpoint 72737822 + 129140163 z. -/
def route222 : Chain :=
  ⟨⟨5443037650, 9663676416⟩, 30, [], 30⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5443037650 9663676416 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 4725054 (mod 8388608): B = 5443262290 (mod 9663676416), clock 30, endpoint 218222471 + 387420489 z. -/
def route223 : Chain :=
  ⟨⟨5443262290, 9663676416⟩, 30, [], 30⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5443262290 9663676416 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 4725143 (mod 8388608): B = 5443364818 (mod 9663676416), clock 30, endpoint 5892117680 + 10460353203 z. -/
def route224 : Chain :=
  ⟨⟨5443364818, 9663676416⟩, 30, [], 30⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5443364818 9663676416 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 4725347 (mod 8388608): B = 5443599826 (mod 9663676416), clock 30, endpoint 654708008 + 1162261467 z. -/
def route225 : Chain :=
  ⟨⟨5443599826, 9663676416⟩, 30, [], 30⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5443599826 9663676416 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 4725503 (mod 8388608): B = 5443779538 (mod 9663676416), clock 30, endpoint 1964188865 + 3486784401 z. -/
def route226 : Chain :=
  ⟨⟨5443779538, 9663676416⟩, 30, [], 30⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5443779538 9663676416 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 4725598 (mod 8388608): B = 5443888978 (mod 9663676416), clock 30, endpoint 5892685058 + 10460353203 z. -/
def route227 : Chain :=
  ⟨⟨5443888978, 9663676416⟩, 30, [], 30⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5443888978 9663676416 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 4725999 (mod 8388608): B = 5444350930 (mod 9663676416), clock 30, endpoint 72755372 + 129140163 z. -/
def route228 : Chain :=
  ⟨⟨5444350930, 9663676416⟩, 30, [], 30⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5444350930 9663676416 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 4726118 (mod 8388608): B = 5444488018 (mod 9663676416), clock 30, endpoint 218271611 + 387420489 z. -/
def route229 : Chain :=
  ⟨⟨5444488018, 9663676416⟩, 30, [], 30⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5444488018 9663676416 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 4726339 (mod 8388608): B = 5444742610 (mod 9663676416), clock 30, endpoint 1964536355 + 3486784401 z. -/
def route230 : Chain :=
  ⟨⟨5444742610, 9663676416⟩, 30, [], 30⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5444742610 9663676416 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 4726437 (mod 8388608): B = 5444855506 (mod 9663676416), clock 30, endpoint 24254039 + 43046721 z. -/
def route231 : Chain :=
  ⟨⟨5444855506, 9663676416⟩, 30, [], 30⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5444855506 9663676416 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 4727106 (mod 8388608): B = 5445626194 (mod 9663676416), clock 30, endpoint 218317241 + 387420489 z. -/
def route232 : Chain :=
  ⟨⟨5445626194, 9663676416⟩, 30, [], 30⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5445626194 9663676416 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 4727139 (mod 8388608): B = 5445664210 (mod 9663676416), clock 30, endpoint 72772922 + 129140163 z. -/
def route233 : Chain :=
  ⟨⟨5445664210, 9663676416⟩, 30, [], 30⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5445664210 9663676416 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 4727220 (mod 8388608): B = 5445757522 (mod 9663676416), clock 30, endpoint 218322506 + 387420489 z. -/
def route234 : Chain :=
  ⟨⟨5445757522, 9663676416⟩, 30, [], 30⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5445757522 9663676416 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 4727346 (mod 8388608): B = 5445902674 (mod 9663676416), clock 30, endpoint 654984974 + 1162261467 z. -/
def route235 : Chain :=
  ⟨⟨5445902674, 9663676416⟩, 30, [], 30⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5445902674 9663676416 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 4727630 (mod 8388608): B = 5446229842 (mod 9663676416), clock 30, endpoint 655024322 + 1162261467 z. -/
def route236 : Chain :=
  ⟨⟨5446229842, 9663676416⟩, 30, [], 30⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5446229842 9663676416 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 4727758 (mod 8388608): B = 5446377298 (mod 9663676416), clock 30, endpoint 1965126170 + 3486784401 z. -/
def route237 : Chain :=
  ⟨⟨5446377298, 9663676416⟩, 30, [], 30⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5446377298 9663676416 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 4727872 (mod 8388608): B = 5446508626 (mod 9663676416), clock 30, endpoint 1965173555 + 3486784401 z. -/
def route238 : Chain :=
  ⟨⟨5446508626, 9663676416⟩, 30, [], 30⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5446508626 9663676416 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 4727874 (mod 8388608): B = 5446510930 (mod 9663676416), clock 30, endpoint 218352710 + 387420489 z. -/
def route239 : Chain :=
  ⟨⟨5446510930, 9663676416⟩, 30, [], 30⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5446510930 9663676416 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 4727896 (mod 8388608): B = 5446536274 (mod 9663676416), clock 30, endpoint 655061177 + 1162261467 z. -/
def route240 : Chain :=
  ⟨⟨5446536274, 9663676416⟩, 30, [], 30⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5446536274 9663676416 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 4728254 (mod 8388608): B = 5446948690 (mod 9663676416), clock 30, endpoint 218370260 + 387420489 z. -/
def route241 : Chain :=
  ⟨⟨5446948690, 9663676416⟩, 30, [], 30⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5446948690 9663676416 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 4728824 (mod 8388608): B = 5447605330 (mod 9663676416), clock 30, endpoint 218396585 + 387420489 z. -/
def route242 : Chain :=
  ⟨⟨5447605330, 9663676416⟩, 30, [], 30⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5447605330 9663676416 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 4729193 (mod 8388608): B = 5448030418 (mod 9663676416), clock 30, endpoint 655240880 + 1162261467 z. -/
def route243 : Chain :=
  ⟨⟨5448030418, 9663676416⟩, 30, [], 30⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5448030418 9663676416 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 4729281 (mod 8388608): B = 5448131794 (mod 9663676416), clock 30, endpoint 655253072 + 1162261467 z. -/
def route244 : Chain :=
  ⟨⟨5448131794, 9663676416⟩, 30, [], 30⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5448131794 9663676416 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 4729459 (mod 8388608): B = 5448336850 (mod 9663676416), clock 30, endpoint 655277735 + 1162261467 z. -/
def route245 : Chain :=
  ⟨⟨5448336850, 9663676416⟩, 30, [], 30⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5448336850 9663676416 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 4729470 (mod 8388608): B = 5448349522 (mod 9663676416), clock 30, endpoint 218426420 + 387420489 z. -/
def route246 : Chain :=
  ⟨⟨5448349522, 9663676416⟩, 30, [], 30⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5448349522 9663676416 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 4730291 (mod 8388608): B = 5449295314 (mod 9663676416), clock 30, endpoint 218464337 + 387420489 z. -/
def route247 : Chain :=
  ⟨⟨5449295314, 9663676416⟩, 30, [], 30⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5449295314 9663676416 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 4730728 (mod 8388608): B = 5449798738 (mod 9663676416), clock 30, endpoint 655453559 + 1162261467 z. -/
def route248 : Chain :=
  ⟨⟨5449798738, 9663676416⟩, 30, [], 30⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5449798738 9663676416 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 4730856 (mod 8388608): B = 5449946194 (mod 9663676416), clock 30, endpoint 72830144 + 129140163 z. -/
def route249 : Chain :=
  ⟨⟨5449946194, 9663676416⟩, 30, [], 30⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5449946194 9663676416 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 4730901 (mod 8388608): B = 5449998034 (mod 9663676416), clock 30, endpoint 72830837 + 129140163 z. -/
def route250 : Chain :=
  ⟨⟨5449998034, 9663676416⟩, 30, [], 30⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5449998034 9663676416 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 4730954 (mod 8388608): B = 5450059090 (mod 9663676416), clock 30, endpoint 655484870 + 1162261467 z. -/
def route251 : Chain :=
  ⟨⟨5450059090, 9663676416⟩, 30, [], 30⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5450059090 9663676416 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 4731122 (mod 8388608): B = 5450252626 (mod 9663676416), clock 30, endpoint 72834239 + 129140163 z. -/
def route252 : Chain :=
  ⟨⟨5450252626, 9663676416⟩, 30, [], 30⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5450252626 9663676416 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 4731182 (mod 8388608): B = 5450321746 (mod 9663676416), clock 30, endpoint 655516460 + 1162261467 z. -/
def route253 : Chain :=
  ⟨⟨5450321746, 9663676416⟩, 30, [], 30⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5450321746 9663676416 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 4731410 (mod 8388608): B = 5450584402 (mod 9663676416), clock 30, endpoint 655548050 + 1162261467 z. -/
def route254 : Chain :=
  ⟨⟨5450584402, 9663676416⟩, 30, [], 30⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5450584402 9663676416 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 4731431 (mod 8388608): B = 5450608594 (mod 9663676416), clock 30, endpoint 218516987 + 387420489 z. -/
def route255 : Chain :=
  ⟨⟨5450608594, 9663676416⟩, 30, [], 30⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5450608594 9663676416 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 4731448 (mod 8388608): B = 5450628178 (mod 9663676416), clock 30, endpoint 655553315 + 1162261467 z. -/
def route256 : Chain :=
  ⟨⟨5450628178, 9663676416⟩, 30, [], 30⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5450628178 9663676416 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 4731698 (mod 8388608): B = 5450916178 (mod 9663676416), clock 30, endpoint 655587953 + 1162261467 z. -/
def route257 : Chain :=
  ⟨⟨5450916178, 9663676416⟩, 30, [], 30⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5450916178 9663676416 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 4731714 (mod 8388608): B = 5450934610 (mod 9663676416), clock 30, endpoint 655590170 + 1162261467 z. -/
def route258 : Chain :=
  ⟨⟨5450934610, 9663676416⟩, 30, [], 30⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5450934610 9663676416 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 4731790 (mod 8388608): B = 5451022162 (mod 9663676416), clock 30, endpoint 655600700 + 1162261467 z. -/
def route259 : Chain :=
  ⟨⟨5451022162, 9663676416⟩, 30, [], 30⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5451022162 9663676416 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 4731926 (mod 8388608): B = 5451178834 (mod 9663676416), clock 30, endpoint 655619543 + 1162261467 z. -/
def route260 : Chain :=
  ⟨⟨5451178834, 9663676416⟩, 30, [], 30⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5451178834 9663676416 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 4731942 (mod 8388608): B = 5451197266 (mod 9663676416), clock 30, endpoint 655621760 + 1162261467 z. -/
def route261 : Chain :=
  ⟨⟨5451197266, 9663676416⟩, 30, [], 30⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5451197266 9663676416 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 4732343 (mod 8388608): B = 5451659218 (mod 9663676416), clock 30, endpoint 218559107 + 387420489 z. -/
def route262 : Chain :=
  ⟨⟨5451659218, 9663676416⟩, 30, [], 30⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5451659218 9663676416 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 4732661 (mod 8388608): B = 5452025554 (mod 9663676416), clock 30, endpoint 218573795 + 387420489 z. -/
def route263 : Chain :=
  ⟨⟨5452025554, 9663676416⟩, 30, [], 30⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5452025554 9663676416 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 4733250 (mod 8388608): B = 5452704082 (mod 9663676416), clock 30, endpoint 72866999 + 129140163 z. -/
def route264 : Chain :=
  ⟨⟨5452704082, 9663676416⟩, 30, [], 30⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5452704082 9663676416 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 4733939 (mod 8388608): B = 5453497810 (mod 9663676416), clock 30, endpoint 218632817 + 387420489 z. -/
def route265 : Chain :=
  ⟨⟨5453497810, 9663676416⟩, 30, [], 30⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5453497810 9663676416 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 4734046 (mod 8388608): B = 5453621074 (mod 9663676416), clock 30, endpoint 1967739824 + 3486784401 z. -/
def route266 : Chain :=
  ⟨⟨5453621074, 9663676416⟩, 30, [], 30⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5453621074 9663676416 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 4734053 (mod 8388608): B = 5453629138 (mod 9663676416), clock 30, endpoint 218638082 + 387420489 z. -/
def route267 : Chain :=
  ⟨⟨5453629138, 9663676416⟩, 30, [], 30⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5453629138 9663676416 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 4734103 (mod 8388608): B = 5453686738 (mod 9663676416), clock 30, endpoint 655921172 + 1162261467 z. -/
def route268 : Chain :=
  ⟨⟨5453686738, 9663676416⟩, 30, [], 30⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5453686738 9663676416 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 4734200 (mod 8388608): B = 5453798482 (mod 9663676416), clock 30, endpoint 72881624 + 129140163 z. -/
def route269 : Chain :=
  ⟨⟨5453798482, 9663676416⟩, 30, [], 30⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5453798482 9663676416 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 4734321 (mod 8388608): B = 5453937874 (mod 9663676416), clock 30, endpoint 655951376 + 1162261467 z. -/
def route270 : Chain :=
  ⟨⟨5453937874, 9663676416⟩, 30, [], 30⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5453937874 9663676416 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 4734815 (mod 8388608): B = 5454506962 (mod 9663676416), clock 30, endpoint 656019821 + 1162261467 z. -/
def route271 : Chain :=
  ⟨⟨5454506962, 9663676416⟩, 30, [], 30⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5454506962 9663676416 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 4734866 (mod 8388608): B = 5454565714 (mod 9663676416), clock 30, endpoint 1968080660 + 3486784401 z. -/
def route272 : Chain :=
  ⟨⟨5454565714, 9663676416⟩, 30, [], 30⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5454565714 9663676416 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 4734960 (mod 8388608): B = 5454674002 (mod 9663676416), clock 30, endpoint 72893324 + 129140163 z. -/
def route273 : Chain :=
  ⟨⟨5454674002, 9663676416⟩, 30, [], 30⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5454674002 9663676416 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 4735091 (mod 8388608): B = 5454824914 (mod 9663676416), clock 30, endpoint 656058062 + 1162261467 z. -/
def route274 : Chain :=
  ⟨⟨5454824914, 9663676416⟩, 30, [], 30⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5454824914 9663676416 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 4735302 (mod 8388608): B = 5455067986 (mod 9663676416), clock 30, endpoint 72898589 + 129140163 z. -/
def route275 : Chain :=
  ⟨⟨5455067986, 9663676416⟩, 30, [], 30⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5455067986 9663676416 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 4735535 (mod 8388608): B = 5455336402 (mod 9663676416), clock 30, endpoint 218706527 + 387420489 z. -/
def route276 : Chain :=
  ⟨⟨5455336402, 9663676416⟩, 30, [], 30⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5455336402 9663676416 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 4735923 (mod 8388608): B = 5455783378 (mod 9663676416), clock 30, endpoint 218724446 + 387420489 z. -/
def route277 : Chain :=
  ⟨⟨5455783378, 9663676416⟩, 30, [], 30⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5455783378 9663676416 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 4735950 (mod 8388608): B = 5455814482 (mod 9663676416), clock 30, endpoint 656177078 + 1162261467 z. -/
def route278 : Chain :=
  ⟨⟨5455814482, 9663676416⟩, 30, [], 30⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5455814482 9663676416 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 4736178 (mod 8388608): B = 5456077138 (mod 9663676416), clock 30, endpoint 656208668 + 1162261467 z. -/
def route279 : Chain :=
  ⟨⟨5456077138, 9663676416⟩, 30, [], 30⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5456077138 9663676416 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 4736216 (mod 8388608): B = 5456120914 (mod 9663676416), clock 30, endpoint 656213933 + 1162261467 z. -/
def route280 : Chain :=
  ⟨⟨5456120914, 9663676416⟩, 30, [], 30⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5456120914 9663676416 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 4736447 (mod 8388608): B = 5456387026 (mod 9663676416), clock 30, endpoint 218748647 + 387420489 z. -/
def route281 : Chain :=
  ⟨⟨5456387026, 9663676416⟩, 30, [], 30⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5456387026 9663676416 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 4736455 (mod 8388608): B = 5456396242 (mod 9663676416), clock 30, endpoint 218749016 + 387420489 z. -/
def route282 : Chain :=
  ⟨⟨5456396242, 9663676416⟩, 30, [], 30⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5456396242 9663676416 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 4736485 (mod 8388608): B = 5456430802 (mod 9663676416), clock 30, endpoint 218750402 + 387420489 z. -/
def route283 : Chain :=
  ⟨⟨5456430802, 9663676416⟩, 30, [], 30⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5456430802 9663676416 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 4736839 (mod 8388608): B = 5456838610 (mod 9663676416), clock 30, endpoint 656300252 + 1162261467 z. -/
def route284 : Chain :=
  ⟨⟨5456838610, 9663676416⟩, 30, [], 30⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5456838610 9663676416 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 4737253 (mod 8388608): B = 5457315538 (mod 9663676416), clock 30, endpoint 218785871 + 387420489 z. -/
def route285 : Chain :=
  ⟨⟨5457315538, 9663676416⟩, 30, [], 30⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5457315538 9663676416 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 4737257 (mod 8388608): B = 5457320146 (mod 9663676416), clock 30, endpoint 656358167 + 1162261467 z. -/
def route286 : Chain :=
  ⟨⟨5457320146, 9663676416⟩, 30, [], 30⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5457320146 9663676416 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 4737882 (mod 8388608): B = 5458040146 (mod 9663676416), clock 30, endpoint 1969334282 + 3486784401 z. -/
def route287 : Chain :=
  ⟨⟨5458040146, 9663676416⟩, 30, [], 30⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5458040146 9663676416 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 4738043 (mod 8388608): B = 5458225618 (mod 9663676416), clock 30, endpoint 218822357 + 387420489 z. -/
def route288 : Chain :=
  ⟨⟨5458225618, 9663676416⟩, 30, [], 30⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5458225618 9663676416 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 4738248 (mod 8388608): B = 5458461778 (mod 9663676416), clock 30, endpoint 656495471 + 1162261467 z. -/
def route289 : Chain :=
  ⟨⟨5458461778, 9663676416⟩, 30, [], 30⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5458461778 9663676416 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 4738461 (mod 8388608): B = 5458707154 (mod 9663676416), clock 30, endpoint 218841662 + 387420489 z. -/
def route290 : Chain :=
  ⟨⟨5458707154, 9663676416⟩, 30, [], 30⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5458707154 9663676416 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 4738731 (mod 8388608): B = 5459018194 (mod 9663676416), clock 30, endpoint 656562392 + 1162261467 z. -/
def route291 : Chain :=
  ⟨⟨5459018194, 9663676416⟩, 30, [], 30⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5459018194 9663676416 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 4738942 (mod 8388608): B = 5459261266 (mod 9663676416), clock 30, endpoint 656591627 + 1162261467 z. -/
def route292 : Chain :=
  ⟨⟨5459261266, 9663676416⟩, 30, [], 30⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5459261266 9663676416 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 4739285 (mod 8388608): B = 5459656402 (mod 9663676416), clock 30, endpoint 72959906 + 129140163 z. -/
def route293 : Chain :=
  ⟨⟨5459656402, 9663676416⟩, 30, [], 30⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5459656402 9663676416 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 4739349 (mod 8388608): B = 5459730130 (mod 9663676416), clock 30, endpoint 218882675 + 387420489 z. -/
def route294 : Chain :=
  ⟨⟨5459730130, 9663676416⟩, 30, [], 30⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5459730130 9663676416 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 4739703 (mod 8388608): B = 5460137938 (mod 9663676416), clock 30, endpoint 72966341 + 129140163 z. -/
def route295 : Chain :=
  ⟨⟨5460137938, 9663676416⟩, 30, [], 30⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5460137938 9663676416 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 4740127 (mod 8388608): B = 5460626386 (mod 9663676416), clock 30, endpoint 656755811 + 1162261467 z. -/
def route296 : Chain :=
  ⟨⟨5460626386, 9663676416⟩, 30, [], 30⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5460626386 9663676416 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 4740355 (mod 8388608): B = 5460889042 (mod 9663676416), clock 30, endpoint 656787401 + 1162261467 z. -/
def route297 : Chain :=
  ⟨⟨5460889042, 9663676416⟩, 30, [], 30⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5460889042 9663676416 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 4740463 (mod 8388608): B = 5461013458 (mod 9663676416), clock 30, endpoint 72978041 + 129140163 z. -/
def route298 : Chain :=
  ⟨⟨5461013458, 9663676416⟩, 30, [], 30⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5461013458 9663676416 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 4741798 (mod 8388608): B = 5462551378 (mod 9663676416), clock 30, endpoint 218995778 + 387420489 z. -/
def route299 : Chain :=
  ⟨⟨5462551378, 9663676416⟩, 30, [], 30⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5462551378 9663676416 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 4741897 (mod 8388608): B = 5462665426 (mod 9663676416), clock 30, endpoint 219000350 + 387420489 z. -/
def route300 : Chain :=
  ⟨⟨5462665426, 9663676416⟩, 30, [], 30⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5462665426 9663676416 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 4741907 (mod 8388608): B = 5462676946 (mod 9663676416), clock 30, endpoint 73000271 + 129140163 z. -/
def route301 : Chain :=
  ⟨⟨5462676946, 9663676416⟩, 30, [], 30⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5462676946 9663676416 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 4742772 (mod 8388608): B = 5463673426 (mod 9663676416), clock 30, endpoint 657122282 + 1162261467 z. -/
def route302 : Chain :=
  ⟨⟨5463673426, 9663676416⟩, 30, [], 30⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5463673426 9663676416 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 4742983 (mod 8388608): B = 5463916498 (mod 9663676416), clock 30, endpoint 219050507 + 387420489 z. -/
def route303 : Chain :=
  ⟨⟨5463916498, 9663676416⟩, 30, [], 30⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5463916498 9663676416 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 4743000 (mod 8388608): B = 5463936082 (mod 9663676416), clock 30, endpoint 657153872 + 1162261467 z. -/
def route304 : Chain :=
  ⟨⟨5463936082, 9663676416⟩, 30, [], 30⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5463936082 9663676416 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 4743117 (mod 8388608): B = 5464070866 (mod 9663676416), clock 30, endpoint 657170084 + 1162261467 z. -/
def route305 : Chain :=
  ⟨⟨5464070866, 9663676416⟩, 30, [], 30⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5464070866 9663676416 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 4743351 (mod 8388608): B = 5464340434 (mod 9663676416), clock 30, endpoint 1971607511 + 3486784401 z. -/
def route306 : Chain :=
  ⟨⟨5464340434, 9663676416⟩, 30, [], 30⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5464340434 9663676416 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 4743406 (mod 8388608): B = 5464403794 (mod 9663676416), clock 30, endpoint 657210125 + 1162261467 z. -/
def route307 : Chain :=
  ⟨⟨5464403794, 9663676416⟩, 30, [], 30⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5464403794 9663676416 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 4743440 (mod 8388608): B = 5464442962 (mod 9663676416), clock 30, endpoint 219071612 + 387420489 z. -/
def route308 : Chain :=
  ⟨⟨5464442962, 9663676416⟩, 30, [], 30⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5464442962 9663676416 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 4743622 (mod 8388608): B = 5464652626 (mod 9663676416), clock 30, endpoint 219080018 + 387420489 z. -/
def route309 : Chain :=
  ⟨⟨5464652626, 9663676416⟩, 30, [], 30⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5464652626 9663676416 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 4743710 (mod 8388608): B = 5464754002 (mod 9663676416), clock 30, endpoint 657252245 + 1162261467 z. -/
def route310 : Chain :=
  ⟨⟨5464754002, 9663676416⟩, 30, [], 30⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5464754002 9663676416 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 4744113 (mod 8388608): B = 5465218258 (mod 9663676416), clock 30, endpoint 657308081 + 1162261467 z. -/
def route311 : Chain :=
  ⟨⟨5465218258, 9663676416⟩, 30, [], 30⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5465218258 9663676416 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 4744174 (mod 8388608): B = 5465288530 (mod 9663676416), clock 30, endpoint 5915848790 + 10460353203 z. -/
def route312 : Chain :=
  ⟨⟨5465288530, 9663676416⟩, 30, [], 30⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5465288530 9663676416 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 4744375 (mod 8388608): B = 5465520082 (mod 9663676416), clock 30, endpoint 5916099431 + 10460353203 z. -/
def route313 : Chain :=
  ⟨⟨5465520082, 9663676416⟩, 30, [], 30⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5465520082 9663676416 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 4744443 (mod 8388608): B = 5465598418 (mod 9663676416), clock 30, endpoint 219117935 + 387420489 z. -/
def route314 : Chain :=
  ⟨⟨5465598418, 9663676416⟩, 30, [], 30⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5465598418 9663676416 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 4744607 (mod 8388608): B = 5465787346 (mod 9663676416), clock 30, endpoint 657376526 + 1162261467 z. -/
def route315 : Chain :=
  ⟨⟨5465787346, 9663676416⟩, 30, [], 30⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5465787346 9663676416 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 4745139 (mod 8388608): B = 5466400210 (mod 9663676416), clock 30, endpoint 657450236 + 1162261467 z. -/
def route316 : Chain :=
  ⟨⟨5466400210, 9663676416⟩, 30, [], 30⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5466400210 9663676416 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 4745363 (mod 8388608): B = 5466658258 (mod 9663676416), clock 30, endpoint 1972443818 + 3486784401 z. -/
def route317 : Chain :=
  ⟨⟨5466658258, 9663676416⟩, 30, [], 30⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5466658258 9663676416 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 4745598 (mod 8388608): B = 5466928978 (mod 9663676416), clock 30, endpoint 219171278 + 387420489 z. -/
def route318 : Chain :=
  ⟨⟨5466928978, 9663676416⟩, 30, [], 30⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5466928978 9663676416 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 4746560 (mod 8388608): B = 5468037202 (mod 9663676416), clock 30, endpoint 657647120 + 1162261467 z. -/
def route319 : Chain :=
  ⟨⟨5468037202, 9663676416⟩, 30, [], 30⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5468037202 9663676416 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 4746687 (mod 8388608): B = 5468183506 (mod 9663676416), clock 30, endpoint 657664715 + 1162261467 z. -/
def route320 : Chain :=
  ⟨⟨5468183506, 9663676416⟩, 30, [], 30⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5468183506 9663676416 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 4747029 (mod 8388608): B = 5468577490 (mod 9663676416), clock 30, endpoint 24359708 + 43046721 z. -/
def route321 : Chain :=
  ⟨⟨5468577490, 9663676416⟩, 30, [], 30⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5468577490 9663676416 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 4747736 (mod 8388608): B = 5469391954 (mod 9663676416), clock 30, endpoint 657810056 + 1162261467 z. -/
def route322 : Chain :=
  ⟨⟨5469391954, 9663676416⟩, 30, [], 30⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5469391954 9663676416 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 4747759 (mod 8388608): B = 5469418450 (mod 9663676416), clock 30, endpoint 73090361 + 129140163 z. -/
def route323 : Chain :=
  ⟨⟨5469418450, 9663676416⟩, 30, [], 30⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5469418450 9663676416 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 4747814 (mod 8388608): B = 5469481810 (mod 9663676416), clock 30, endpoint 657820865 + 1162261467 z. -/
def route324 : Chain :=
  ⟨⟨5469481810, 9663676416⟩, 30, [], 30⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5469481810 9663676416 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 4747959 (mod 8388608): B = 5469648850 (mod 9663676416), clock 30, endpoint 5920568579 + 10460353203 z. -/
def route325 : Chain :=
  ⟨⟨5469648850, 9663676416⟩, 30, [], 30⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5469648850 9663676416 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 4748517 (mod 8388608): B = 5470291666 (mod 9663676416), clock 30, endpoint 219306089 + 387420489 z. -/
def route326 : Chain :=
  ⟨⟨5470291666, 9663676416⟩, 30, [], 30⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5470291666 9663676416 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 4749128 (mod 8388608): B = 5470995538 (mod 9663676416), clock 30, endpoint 1974008762 + 3486784401 z. -/
def route327 : Chain :=
  ⟨⟨5470995538, 9663676416⟩, 30, [], 30⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5470995538 9663676416 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 4749182 (mod 8388608): B = 5471057746 (mod 9663676416), clock 30, endpoint 658010405 + 1162261467 z. -/
def route328 : Chain :=
  ⟨⟨5471057746, 9663676416⟩, 30, [], 30⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5471057746 9663676416 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 4749657 (mod 8388608): B = 5471604946 (mod 9663676416), clock 30, endpoint 219358739 + 387420489 z. -/
def route329 : Chain :=
  ⟨⟨5471604946, 9663676416⟩, 30, [], 30⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5471604946 9663676416 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 4749765 (mod 8388608): B = 5471729362 (mod 9663676416), clock 30, endpoint 24373748 + 43046721 z. -/
def route330 : Chain :=
  ⟨⟨5471729362, 9663676416⟩, 30, [], 30⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5471729362 9663676416 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 4750740 (mod 8388608): B = 5472852562 (mod 9663676416), clock 30, endpoint 658226267 + 1162261467 z. -/
def route331 : Chain :=
  ⟨⟨5472852562, 9663676416⟩, 30, [], 30⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5472852562 9663676416 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 4750987 (mod 8388608): B = 5473137106 (mod 9663676416), clock 30, endpoint 219420164 + 387420489 z. -/
def route332 : Chain :=
  ⟨⟨5473137106, 9663676416⟩, 30, [], 30⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5473137106 9663676416 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 4751303 (mod 8388608): B = 5473501138 (mod 9663676416), clock 30, endpoint 658304273 + 1162261467 z. -/
def route333 : Chain :=
  ⟨⟨5473501138, 9663676416⟩, 30, [], 30⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5473501138 9663676416 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 4751595 (mod 8388608): B = 5473837522 (mod 9663676416), clock 30, endpoint 219448244 + 387420489 z. -/
def route334 : Chain :=
  ⟨⟨5473837522, 9663676416⟩, 30, [], 30⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5473837522 9663676416 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 4751742 (mod 8388608): B = 5474006866 (mod 9663676416), clock 30, endpoint 73151678 + 129140163 z. -/
def route335 : Chain :=
  ⟨⟨5474006866, 9663676416⟩, 30, [], 30⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5474006866 9663676416 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 4751939 (mod 8388608): B = 5474233810 (mod 9663676416), clock 30, endpoint 73154711 + 129140163 z. -/
def route336 : Chain :=
  ⟨⟨5474233810, 9663676416⟩, 30, [], 30⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5474233810 9663676416 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 4752103 (mod 8388608): B = 5474422738 (mod 9663676416), clock 30, endpoint 219471707 + 387420489 z. -/
def route337 : Chain :=
  ⟨⟨5474422738, 9663676416⟩, 30, [], 30⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5474422738 9663676416 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 4752135 (mod 8388608): B = 5474459602 (mod 9663676416), clock 30, endpoint 219473183 + 387420489 z. -/
def route338 : Chain :=
  ⟨⟨5474459602, 9663676416⟩, 30, [], 30⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5474459602 9663676416 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 4752466 (mod 8388608): B = 5474840914 (mod 9663676416), clock 30, endpoint 658465409 + 1162261467 z. -/
def route339 : Chain :=
  ⟨⟨5474840914, 9663676416⟩, 30, [], 30⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5474840914 9663676416 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 4752735 (mod 8388608): B = 5475150802 (mod 9663676416), clock 30, endpoint 219500894 + 387420489 z. -/
def route340 : Chain :=
  ⟨⟨5475150802, 9663676416⟩, 30, [], 30⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5475150802 9663676416 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 4752743 (mod 8388608): B = 5475160018 (mod 9663676416), clock 30, endpoint 219501263 + 387420489 z. -/
def route341 : Chain :=
  ⟨⟨5475160018, 9663676416⟩, 30, [], 30⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5475160018 9663676416 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 4752798 (mod 8388608): B = 5475223378 (mod 9663676416), clock 30, endpoint 658511408 + 1162261467 z. -/
def route342 : Chain :=
  ⟨⟨5475223378, 9663676416⟩, 30, [], 30⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5475223378 9663676416 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 4752823 (mod 8388608): B = 5475252178 (mod 9663676416), clock 30, endpoint 658514873 + 1162261467 z. -/
def route343 : Chain :=
  ⟨⟨5475252178, 9663676416⟩, 30, [], 30⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5475252178 9663676416 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 4752963 (mod 8388608): B = 5475413458 (mod 9663676416), clock 30, endpoint 219511424 + 387420489 z. -/
def route344 : Chain :=
  ⟨⟨5475413458, 9663676416⟩, 30, [], 30⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5475413458 9663676416 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 4752975 (mod 8388608): B = 5475427282 (mod 9663676416), clock 30, endpoint 658535933 + 1162261467 z. -/
def route345 : Chain :=
  ⟨⟨5475427282, 9663676416⟩, 30, [], 30⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5475427282 9663676416 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 4753001 (mod 8388608): B = 5475457234 (mod 9663676416), clock 30, endpoint 219513179 + 387420489 z. -/
def route346 : Chain :=
  ⟨⟨5475457234, 9663676416⟩, 30, [], 30⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5475457234 9663676416 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 4753273 (mod 8388608): B = 5475770578 (mod 9663676416), clock 30, endpoint 8130584 + 14348907 z. -/
def route347 : Chain :=
  ⟨⟨5475770578, 9663676416⟩, 30, [], 30⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5475770578 9663676416 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 4753541 (mod 8388608): B = 5476079314 (mod 9663676416), clock 30, endpoint 219538118 + 387420489 z. -/
def route348 : Chain :=
  ⟨⟨5476079314, 9663676416⟩, 30, [], 30⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5476079314 9663676416 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 4754437 (mod 8388608): B = 5477111506 (mod 9663676416), clock 30, endpoint 658738496 + 1162261467 z. -/
def route349 : Chain :=
  ⟨⟨5477111506, 9663676416⟩, 30, [], 30⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5477111506 9663676416 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 4754605 (mod 8388608): B = 5477305042 (mod 9663676416), clock 30, endpoint 219587258 + 387420489 z. -/
def route350 : Chain :=
  ⟨⟨5477305042, 9663676416⟩, 30, [], 30⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5477305042 9663676416 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 4754894 (mod 8388608): B = 5477637970 (mod 9663676416), clock 30, endpoint 219600605 + 387420489 z. -/
def route351 : Chain :=
  ⟨⟨5477637970, 9663676416⟩, 30, [], 30⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5477637970 9663676416 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 4755217 (mod 8388608): B = 5478010066 (mod 9663676416), clock 30, endpoint 658846568 + 1162261467 z. -/
def route352 : Chain :=
  ⟨⟨5478010066, 9663676416⟩, 30, [], 30⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5478010066 9663676416 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 4755345 (mod 8388608): B = 5478157522 (mod 9663676416), clock 30, endpoint 73207145 + 129140163 z. -/
def route353 : Chain :=
  ⟨⟨5478157522, 9663676416⟩, 30, [], 30⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5478157522 9663676416 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 4755975 (mod 8388608): B = 5478883282 (mod 9663676416), clock 30, endpoint 658951589 + 1162261467 z. -/
def route354 : Chain :=
  ⟨⟨5478883282, 9663676416⟩, 30, [], 30⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5478883282 9663676416 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 4757400 (mod 8388608): B = 5480524882 (mod 9663676416), clock 30, endpoint 1977447077 + 3486784401 z. -/
def route355 : Chain :=
  ⟨⟨5480524882, 9663676416⟩, 30, [], 30⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5480524882 9663676416 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 4758254 (mod 8388608): B = 5481508690 (mod 9663676416), clock 30, endpoint 1977802049 + 3486784401 z. -/
def route356 : Chain :=
  ⟨⟨5481508690, 9663676416⟩, 30, [], 30⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5481508690 9663676416 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 4758770 (mod 8388608): B = 5482103122 (mod 9663676416), clock 30, endpoint 219779615 + 387420489 z. -/
def route357 : Chain :=
  ⟨⟨5482103122, 9663676416⟩, 30, [], 30⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5482103122 9663676416 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 4758922 (mod 8388608): B = 5482278226 (mod 9663676416), clock 30, endpoint 219786635 + 387420489 z. -/
def route358 : Chain :=
  ⟨⟨5482278226, 9663676416⟩, 30, [], 30⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5482278226 9663676416 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 4759031 (mod 8388608): B = 5482403794 (mod 9663676416), clock 30, endpoint 73263890 + 129140163 z. -/
def route359 : Chain :=
  ⟨⟨5482403794, 9663676416⟩, 30, [], 30⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5482403794 9663676416 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 4759143 (mod 8388608): B = 5482532818 (mod 9663676416), clock 30, endpoint 1978171571 + 3486784401 z. -/
def route360 : Chain :=
  ⟨⟨5482532818, 9663676416⟩, 30, [], 30⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5482532818 9663676416 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 4759454 (mod 8388608): B = 5482891090 (mod 9663676416), clock 30, endpoint 219811205 + 387420489 z. -/
def route361 : Chain :=
  ⟨⟨5482891090, 9663676416⟩, 30, [], 30⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5482891090 9663676416 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 4759538 (mod 8388608): B = 5482987858 (mod 9663676416), clock 30, endpoint 219815084 + 387420489 z. -/
def route362 : Chain :=
  ⟨⟨5482987858, 9663676416⟩, 30, [], 30⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5482987858 9663676416 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 4759576 (mod 8388608): B = 5483031634 (mod 9663676416), clock 30, endpoint 219816839 + 387420489 z. -/
def route363 : Chain :=
  ⟨⟨5483031634, 9663676416⟩, 30, [], 30⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5483031634 9663676416 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 4759684 (mod 8388608): B = 5483156050 (mod 9663676416), clock 30, endpoint 73273943 + 129140163 z. -/
def route364 : Chain :=
  ⟨⟨5483156050, 9663676416⟩, 30, [], 30⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5483156050 9663676416 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 4760147 (mod 8388608): B = 5483689426 (mod 9663676416), clock 30, endpoint 73281071 + 129140163 z. -/
def route365 : Chain :=
  ⟨⟨5483689426, 9663676416⟩, 30, [], 30⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5483689426 9663676416 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 4760171 (mod 8388608): B = 5483717074 (mod 9663676416), clock 30, endpoint 73281440 + 129140163 z. -/
def route366 : Chain :=
  ⟨⟨5483717074, 9663676416⟩, 30, [], 30⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5483717074 9663676416 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 4760830 (mod 8388608): B = 5484476242 (mod 9663676416), clock 30, endpoint 219874754 + 387420489 z. -/
def route367 : Chain :=
  ⟨⟨5484476242, 9663676416⟩, 30, [], 30⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5484476242 9663676416 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 4761134 (mod 8388608): B = 5484826450 (mod 9663676416), clock 30, endpoint 219888794 + 387420489 z. -/
def route368 : Chain :=
  ⟨⟨5484826450, 9663676416⟩, 30, [], 30⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5484826450 9663676416 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 4761400 (mod 8388608): B = 5485132882 (mod 9663676416), clock 30, endpoint 219901079 + 387420489 z. -/
def route369 : Chain :=
  ⟨⟨5485132882, 9663676416⟩, 30, [], 30⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5485132882 9663676416 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 4761539 (mod 8388608): B = 5485293010 (mod 9663676416), clock 30, endpoint 73302500 + 129140163 z. -/
def route370 : Chain :=
  ⟨⟨5485293010, 9663676416⟩, 30, [], 30⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5485293010 9663676416 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 4761615 (mod 8388608): B = 5485380562 (mod 9663676416), clock 30, endpoint 73303670 + 129140163 z. -/
def route371 : Chain :=
  ⟨⟨5485380562, 9663676416⟩, 30, [], 30⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5485380562 9663676416 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 4762039 (mod 8388608): B = 5485869010 (mod 9663676416), clock 30, endpoint 1979375312 + 3486784401 z. -/
def route372 : Chain :=
  ⟨⟨5485869010, 9663676416⟩, 30, [], 30⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5485869010 9663676416 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 4762046 (mod 8388608): B = 5485877074 (mod 9663676416), clock 30, endpoint 219930914 + 387420489 z. -/
def route373 : Chain :=
  ⟨⟨5485877074, 9663676416⟩, 30, [], 30⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5485877074 9663676416 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 4762451 (mod 8388608): B = 5486343634 (mod 9663676416), clock 30, endpoint 73316540 + 129140163 z. -/
def route374 : Chain :=
  ⟨⟨5486343634, 9663676416⟩, 30, [], 30⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5486343634 9663676416 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 4762670 (mod 8388608): B = 5486595922 (mod 9663676416), clock 30, endpoint 17816738312 + 31381059609 z. -/
def route375 : Chain :=
  ⟨⟨5486595922, 9663676416⟩, 30, [], 30⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5486595922 9663676416 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 4763014 (mod 8388608): B = 5486992210 (mod 9663676416), clock 30, endpoint 73325207 + 129140163 z. -/
def route376 : Chain :=
  ⟨⟨5486992210, 9663676416⟩, 30, [], 30⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5486992210 9663676416 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 4763274 (mod 8388608): B = 5487291730 (mod 9663676416), clock 30, endpoint 659962883 + 1162261467 z. -/
def route377 : Chain :=
  ⟨⟨5487291730, 9663676416⟩, 30, [], 30⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5487291730 9663676416 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 4763363 (mod 8388608): B = 5487394258 (mod 9663676416), clock 30, endpoint 73330580 + 129140163 z. -/
def route378 : Chain :=
  ⟨⟨5487394258, 9663676416⟩, 30, [], 30⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5487394258 9663676416 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 4763923 (mod 8388608): B = 5488039378 (mod 9663676416), clock 30, endpoint 73339202 + 129140163 z. -/
def route379 : Chain :=
  ⟨⟨5488039378, 9663676416⟩, 30, [], 30⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5488039378 9663676416 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 4764114 (mod 8388608): B = 5488259410 (mod 9663676416), clock 30, endpoint 1980237800 + 3486784401 z. -/
def route380 : Chain :=
  ⟨⟨5488259410, 9663676416⟩, 30, [], 30⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5488259410 9663676416 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 4764120 (mod 8388608): B = 5488266322 (mod 9663676416), clock 30, endpoint 1980240293 + 3486784401 z. -/
def route381 : Chain :=
  ⟨⟨5488266322, 9663676416⟩, 30, [], 30⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5488266322 9663676416 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 4764230 (mod 8388608): B = 5488393042 (mod 9663676416), clock 30, endpoint 73343927 + 129140163 z. -/
def route382 : Chain :=
  ⟨⟨5488393042, 9663676416⟩, 30, [], 30⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5488393042 9663676416 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 4764693 (mod 8388608): B = 5488926418 (mod 9663676416), clock 30, endpoint 73351055 + 129140163 z. -/
def route383 : Chain :=
  ⟨⟨5488926418, 9663676416⟩, 30, [], 30⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5488926418 9663676416 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 4765375 (mod 8388608): B = 5489712082 (mod 9663676416), clock 30, endpoint 220084661 + 387420489 z. -/
def route384 : Chain :=
  ⟨⟨5489712082, 9663676416⟩, 30, [], 30⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5489712082 9663676416 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 4766959 (mod 8388608): B = 5491536850 (mod 9663676416), clock 30, endpoint 660473453 + 1162261467 z. -/
def route385 : Chain :=
  ⟨⟨5491536850, 9663676416⟩, 30, [], 30⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5491536850 9663676416 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 4767293 (mod 8388608): B = 5491921618 (mod 9663676416), clock 30, endpoint 24463694 + 43046721 z. -/
def route386 : Chain :=
  ⟨⟨5491921618, 9663676416⟩, 30, [], 30⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5491921618 9663676416 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 4767550 (mod 8388608): B = 5492217682 (mod 9663676416), clock 30, endpoint 73395038 + 129140163 z. -/
def route387 : Chain :=
  ⟨⟨5492217682, 9663676416⟩, 30, [], 30⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5492217682 9663676416 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 4767667 (mod 8388608): B = 5492352466 (mod 9663676416), clock 30, endpoint 660571544 + 1162261467 z. -/
def route388 : Chain :=
  ⟨⟨5492352466, 9663676416⟩, 30, [], 30⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5492352466 9663676416 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 4767701 (mod 8388608): B = 5492391634 (mod 9663676416), clock 30, endpoint 220192085 + 387420489 z. -/
def route389 : Chain :=
  ⟨⟨5492391634, 9663676416⟩, 30, [], 30⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5492391634 9663676416 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 4767807 (mod 8388608): B = 5492513746 (mod 9663676416), clock 30, endpoint 220196981 + 387420489 z. -/
def route390 : Chain :=
  ⟨⟨5492513746, 9663676416⟩, 30, [], 30⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5492513746 9663676416 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 4768298 (mod 8388608): B = 5493079378 (mod 9663676416), clock 30, endpoint 660658970 + 1162261467 z. -/
def route391 : Chain :=
  ⟨⟨5493079378, 9663676416⟩, 30, [], 30⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5493079378 9663676416 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 4768575 (mod 8388608): B = 5493398482 (mod 9663676416), clock 30, endpoint 220232450 + 387420489 z. -/
def route392 : Chain :=
  ⟨⟨5493398482, 9663676416⟩, 30, [], 30⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5493398482 9663676416 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 4768754 (mod 8388608): B = 5493604690 (mod 9663676416), clock 30, endpoint 660722150 + 1162261467 z. -/
def route393 : Chain :=
  ⟨⟨5493604690, 9663676416⟩, 30, [], 30⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5493604690 9663676416 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 4769387 (mod 8388608): B = 5494333906 (mod 9663676416), clock 30, endpoint 24474440 + 43046721 z. -/
def route394 : Chain :=
  ⟨⟨5494333906, 9663676416⟩, 30, [], 30⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5494333906 9663676416 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 4770279 (mod 8388608): B = 5495361490 (mod 9663676416), clock 30, endpoint 73437050 + 129140163 z. -/
def route395 : Chain :=
  ⟨⟨5495361490, 9663676416⟩, 30, [], 30⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5495361490 9663676416 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 4770341 (mod 8388608): B = 5495432914 (mod 9663676416), clock 30, endpoint 73438004 + 129140163 z. -/
def route396 : Chain :=
  ⟨⟨5495432914, 9663676416⟩, 30, [], 30⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5495432914 9663676416 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 4770886 (mod 8388608): B = 5496060754 (mod 9663676416), clock 30, endpoint 1983052631 + 3486784401 z. -/
def route397 : Chain :=
  ⟨⟨5496060754, 9663676416⟩, 30, [], 30⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5496060754 9663676416 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 4770954 (mod 8388608): B = 5496139090 (mod 9663676416), clock 30, endpoint 220342322 + 387420489 z. -/
def route398 : Chain :=
  ⟨⟨5496139090, 9663676416⟩, 30, [], 30⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5496139090 9663676416 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 4771277 (mod 8388608): B = 5496511186 (mod 9663676416), clock 30, endpoint 661071719 + 1162261467 z. -/
def route399 : Chain :=
  ⟨⟨5496511186, 9663676416⟩, 30, [], 30⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5496511186 9663676416 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 4771391 (mod 8388608): B = 5496642514 (mod 9663676416), clock 30, endpoint 661087514 + 1162261467 z. -/
def route400 : Chain :=
  ⟨⟨5496642514, 9663676416⟩, 30, [], 30⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5496642514 9663676416 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 4771557 (mod 8388608): B = 5496833746 (mod 9663676416), clock 30, endpoint 73456724 + 129140163 z. -/
def route401 : Chain :=
  ⟨⟨5496833746, 9663676416⟩, 30, [], 30⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5496833746 9663676416 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 4771975 (mod 8388608): B = 5497315282 (mod 9663676416), clock 30, endpoint 73463159 + 129140163 z. -/
def route402 : Chain :=
  ⟨⟨5497315282, 9663676416⟩, 30, [], 30⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5497315282 9663676416 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 4772075 (mod 8388608): B = 5497430482 (mod 9663676416), clock 30, endpoint 661182284 + 1162261467 z. -/
def route403 : Chain :=
  ⟨⟨5497430482, 9663676416⟩, 30, [], 30⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5497430482 9663676416 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 4772999 (mod 8388608): B = 5498494930 (mod 9663676416), clock 30, endpoint 1983930914 + 3486784401 z. -/
def route404 : Chain :=
  ⟨⟨5498494930, 9663676416⟩, 30, [], 30⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5498494930 9663676416 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 4773029 (mod 8388608): B = 5498529490 (mod 9663676416), clock 30, endpoint 220438154 + 387420489 z. -/
def route405 : Chain :=
  ⟨⟨5498529490, 9663676416⟩, 30, [], 30⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5498529490 9663676416 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 4773243 (mod 8388608): B = 5498776018 (mod 9663676416), clock 30, endpoint 73482680 + 129140163 z. -/
def route406 : Chain :=
  ⟨⟨5498776018, 9663676416⟩, 30, [], 30⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5498776018 9663676416 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 4773866 (mod 8388608): B = 5499493714 (mod 9663676416), clock 30, endpoint 661430429 + 1162261467 z. -/
def route407 : Chain :=
  ⟨⟨5499493714, 9663676416⟩, 30, [], 30⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5499493714 9663676416 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 4773951 (mod 8388608): B = 5499591634 (mod 9663676416), clock 30, endpoint 73493579 + 129140163 z. -/
def route408 : Chain :=
  ⟨⟨5499591634, 9663676416⟩, 30, [], 30⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5499591634 9663676416 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 4774072 (mod 8388608): B = 5499731026 (mod 9663676416), clock 30, endpoint 661458971 + 1162261467 z. -/
def route409 : Chain :=
  ⟨⟨5499731026, 9663676416⟩, 30, [], 30⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5499731026 9663676416 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 4774245 (mod 8388608): B = 5499930322 (mod 9663676416), clock 30, endpoint 220494314 + 387420489 z. -/
def route410 : Chain :=
  ⟨⟨5499930322, 9663676416⟩, 30, [], 30⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5499930322 9663676416 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 4774382 (mod 8388608): B = 5500088146 (mod 9663676416), clock 30, endpoint 220500641 + 387420489 z. -/
def route411 : Chain :=
  ⟨⟨5500088146, 9663676416⟩, 30, [], 30⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5500088146 9663676416 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 4774664 (mod 8388608): B = 5500413010 (mod 9663676416), clock 30, endpoint 661540994 + 1162261467 z. -/
def route412 : Chain :=
  ⟨⟨5500413010, 9663676416⟩, 30, [], 30⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5500413010 9663676416 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 4775319 (mod 8388608): B = 5501167570 (mod 9663676416), clock 30, endpoint 73514639 + 129140163 z. -/
def route413 : Chain :=
  ⟨⟨5501167570, 9663676416⟩, 30, [], 30⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5501167570 9663676416 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 4775370 (mod 8388608): B = 5501226322 (mod 9663676416), clock 30, endpoint 220546271 + 387420489 z. -/
def route414 : Chain :=
  ⟨⟨5501226322, 9663676416⟩, 30, [], 30⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5501226322 9663676416 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 4775374 (mod 8388608): B = 5501230930 (mod 9663676416), clock 30, endpoint 661639367 + 1162261467 z. -/
def route415 : Chain :=
  ⟨⟨5501230930, 9663676416⟩, 30, [], 30⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5501230930 9663676416 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 4775506 (mod 8388608): B = 5501382994 (mod 9663676416), clock 30, endpoint 661657655 + 1162261467 z. -/
def route416 : Chain :=
  ⟨⟨5501382994, 9663676416⟩, 30, [], 30⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5501382994 9663676416 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 4775522 (mod 8388608): B = 5501401426 (mod 9663676416), clock 30, endpoint 220553291 + 387420489 z. -/
def route417 : Chain :=
  ⟨⟨5501401426, 9663676416⟩, 30, [], 30⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5501401426 9663676416 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 4775659 (mod 8388608): B = 5501559250 (mod 9663676416), clock 30, endpoint 1985036564 + 3486784401 z. -/
def route418 : Chain :=
  ⟨⟨5501559250, 9663676416⟩, 30, [], 30⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5501559250 9663676416 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 4775856 (mod 8388608): B = 5501786194 (mod 9663676416), clock 30, endpoint 220568717 + 387420489 z. -/
def route419 : Chain :=
  ⟨⟨5501786194, 9663676416⟩, 30, [], 30⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5501786194 9663676416 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 4775951 (mod 8388608): B = 5501895634 (mod 9663676416), clock 30, endpoint 661719314 + 1162261467 z. -/
def route420 : Chain :=
  ⟨⟨5501895634, 9663676416⟩, 30, [], 30⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5501895634 9663676416 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 4776206 (mod 8388608): B = 5502189394 (mod 9663676416), clock 30, endpoint 220584881 + 387420489 z. -/
def route421 : Chain :=
  ⟨⟨5502189394, 9663676416⟩, 30, [], 30⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5502189394 9663676416 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 4776324 (mod 8388608): B = 5502325330 (mod 9663676416), clock 30, endpoint 661770992 + 1162261467 z. -/
def route422 : Chain :=
  ⟨⟨5502325330, 9663676416⟩, 30, [], 30⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5502325330 9663676416 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 4776662 (mod 8388608): B = 5502714706 (mod 9663676416), clock 30, endpoint 220605941 + 387420489 z. -/
def route423 : Chain :=
  ⟨⟨5502714706, 9663676416⟩, 30, [], 30⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5502714706 9663676416 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 4776689 (mod 8388608): B = 5502745810 (mod 9663676416), clock 30, endpoint 661821563 + 1162261467 z. -/
def route424 : Chain :=
  ⟨⟨5502745810, 9663676416⟩, 30, [], 30⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5502745810 9663676416 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 4776915 (mod 8388608): B = 5503006162 (mod 9663676416), clock 30, endpoint 73539209 + 129140163 z. -/
def route425 : Chain :=
  ⟨⟨5503006162, 9663676416⟩, 30, [], 30⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5503006162 9663676416 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 4777566 (mod 8388608): B = 5503756114 (mod 9663676416), clock 30, endpoint 220647692 + 387420489 z. -/
def route426 : Chain :=
  ⟨⟨5503756114, 9663676416⟩, 30, [], 30⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5503756114 9663676416 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 4777820 (mod 8388608): B = 5504048722 (mod 9663676416), clock 30, endpoint 73553141 + 129140163 z. -/
def route427 : Chain :=
  ⟨⟨5504048722, 9663676416⟩, 30, [], 30⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5504048722 9663676416 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 4777934 (mod 8388608): B = 5504180050 (mod 9663676416), clock 30, endpoint 73554896 + 129140163 z. -/
def route428 : Chain :=
  ⟨⟨5504180050, 9663676416⟩, 30, [], 30⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5504180050 9663676416 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 4778067 (mod 8388608): B = 5504333266 (mod 9663676416), clock 30, endpoint 220670831 + 387420489 z. -/
def route429 : Chain :=
  ⟨⟨5504333266, 9663676416⟩, 30, [], 30⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5504333266 9663676416 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 4779210 (mod 8388608): B = 5505650002 (mod 9663676416), clock 30, endpoint 662170853 + 1162261467 z. -/
def route430 : Chain :=
  ⟨⟨5505650002, 9663676416⟩, 30, [], 30⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5505650002 9663676416 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 4779278 (mod 8388608): B = 5505728338 (mod 9663676416), clock 30, endpoint 73575587 + 129140163 z. -/
def route431 : Chain :=
  ⟨⟨5505728338, 9663676416⟩, 30, [], 30⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5505728338 9663676416 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 4779378 (mod 8388608): B = 5505843538 (mod 9663676416), clock 30, endpoint 73577126 + 129140163 z. -/
def route432 : Chain :=
  ⟨⟨5505843538, 9663676416⟩, 30, [], 30⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5505843538 9663676416 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 4779574 (mod 8388608): B = 5506069330 (mod 9663676416), clock 30, endpoint 662221286 + 1162261467 z. -/
def route433 : Chain :=
  ⟨⟨5506069330, 9663676416⟩, 30, [], 30⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5506069330 9663676416 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 4779596 (mod 8388608): B = 5506094674 (mod 9663676416), clock 30, endpoint 220741445 + 387420489 z. -/
def route434 : Chain :=
  ⟨⟨5506094674, 9663676416⟩, 30, [], 30⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5506094674 9663676416 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 4780568 (mod 8388608): B = 5507214418 (mod 9663676416), clock 30, endpoint 662359007 + 1162261467 z. -/
def route435 : Chain :=
  ⟨⟨5507214418, 9663676416⟩, 30, [], 30⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5507214418 9663676416 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 4780670 (mod 8388608): B = 5507331922 (mod 9663676416), clock 30, endpoint 73597016 + 129140163 z. -/
def route436 : Chain :=
  ⟨⟨5507331922, 9663676416⟩, 30, [], 30⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5507331922 9663676416 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 4780784 (mod 8388608): B = 5507463250 (mod 9663676416), clock 30, endpoint 73598771 + 129140163 z. -/
def route437 : Chain :=
  ⟨⟨5507463250, 9663676416⟩, 30, [], 30⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5507463250 9663676416 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 4780845 (mod 8388608): B = 5507533522 (mod 9663676416), clock 30, endpoint 24533237 + 43046721 z. -/
def route438 : Chain :=
  ⟨⟨5507533522, 9663676416⟩, 30, [], 30⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5507533522 9663676416 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 4780886 (mod 8388608): B = 5507580754 (mod 9663676416), clock 30, endpoint 1987209200 + 3486784401 z. -/
def route439 : Chain :=
  ⟨⟨5507580754, 9663676416⟩, 30, [], 30⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5507580754 9663676416 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 4780898 (mod 8388608): B = 5507594578 (mod 9663676416), clock 30, endpoint 73600526 + 129140163 z. -/
def route440 : Chain :=
  ⟨⟨5507594578, 9663676416⟩, 30, [], 30⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5507594578 9663676416 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 4782207 (mod 8388608): B = 5509102546 (mod 9663676416), clock 30, endpoint 5963274857 + 10460353203 z. -/
def route441 : Chain :=
  ⟨⟨5509102546, 9663676416⟩, 30, [], 30⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5509102546 9663676416 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 4782392 (mod 8388608): B = 5509315666 (mod 9663676416), clock 30, endpoint 220870577 + 387420489 z. -/
def route442 : Chain :=
  ⟨⟨5509315666, 9663676416⟩, 30, [], 30⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5509315666 9663676416 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 4782510 (mod 8388608): B = 5509451602 (mod 9663676416), clock 30, endpoint 1987884227 + 3486784401 z. -/
def route443 : Chain :=
  ⟨⟨5509451602, 9663676416⟩, 30, [], 30⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5509451602 9663676416 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 4783287 (mod 8388608): B = 5510346706 (mod 9663676416), clock 30, endpoint 17893864730 + 31381059609 z. -/
def route444 : Chain :=
  ⟨⟨5510346706, 9663676416⟩, 30, [], 30⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5510346706 9663676416 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 4783598 (mod 8388608): B = 5510704978 (mod 9663676416), clock 30, endpoint 662778821 + 1162261467 z. -/
def route445 : Chain :=
  ⟨⟨5510704978, 9663676416⟩, 30, [], 30⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5510704978 9663676416 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 4783725 (mod 8388608): B = 5510851282 (mod 9663676416), clock 30, endpoint 73644047 + 129140163 z. -/
def route446 : Chain :=
  ⟨⟨5510851282, 9663676416⟩, 30, [], 30⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5510851282 9663676416 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 4783799 (mod 8388608): B = 5510936530 (mod 9663676416), clock 30, endpoint 220935557 + 387420489 z. -/
def route447 : Chain :=
  ⟨⟨5510936530, 9663676416⟩, 30, [], 30⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5510936530 9663676416 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 4783845 (mod 8388608): B = 5510989522 (mod 9663676416), clock 30, endpoint 1988439131 + 3486784401 z. -/
def route448 : Chain :=
  ⟨⟨5510989522, 9663676416⟩, 30, [], 30⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5510989522 9663676416 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 4783943 (mod 8388608): B = 5511102418 (mod 9663676416), clock 30, endpoint 220942208 + 387420489 z. -/
def route449 : Chain :=
  ⟨⟨5511102418, 9663676416⟩, 30, [], 30⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5511102418 9663676416 :=
  path (face J) hinv route449 (by decide +kernel)

/-- n = 4784130 (mod 8388608): B = 5511317842 (mod 9663676416), clock 30, endpoint 662852531 + 1162261467 z. -/
def route450 : Chain :=
  ⟨⟨5511317842, 9663676416⟩, 30, [], 30⟩

theorem line450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5511317842 9663676416 :=
  path (face J) hinv route450 (by decide +kernel)

/-- n = 4784331 (mod 8388608): B = 5511549394 (mod 9663676416), clock 30, endpoint 220960127 + 387420489 z. -/
def route451 : Chain :=
  ⟨⟨5511549394, 9663676416⟩, 30, [], 30⟩

theorem line451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5511549394 9663676416 :=
  path (face J) hinv route451 (by decide +kernel)

/-- n = 4784586 (mod 8388608): B = 5511843154 (mod 9663676416), clock 30, endpoint 662915711 + 1162261467 z. -/
def route452 : Chain :=
  ⟨⟨5511843154, 9663676416⟩, 30, [], 30⟩

theorem line452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5511843154 9663676416 :=
  path (face J) hinv route452 (by decide +kernel)

/-- n = 4784590 (mod 8388608): B = 5511847762 (mod 9663676416), clock 30, endpoint 1988748794 + 3486784401 z. -/
def route453 : Chain :=
  ⟨⟨5511847762, 9663676416⟩, 30, [], 30⟩

theorem line453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5511847762 9663676416 :=
  path (face J) hinv route453 (by decide +kernel)

/-- n = 4784619 (mod 8388608): B = 5511881170 (mod 9663676416), clock 30, endpoint 662920283 + 1162261467 z. -/
def route454 : Chain :=
  ⟨⟨5511881170, 9663676416⟩, 30, [], 30⟩

theorem line454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5511881170 9663676416 :=
  path (face J) hinv route454 (by decide +kernel)

/-- n = 4785171 (mod 8388608): B = 5512517074 (mod 9663676416), clock 30, endpoint 662996765 + 1162261467 z. -/
def route455 : Chain :=
  ⟨⟨5512517074, 9663676416⟩, 30, [], 30⟩

theorem line455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5512517074 9663676416 :=
  path (face J) hinv route455 (by decide +kernel)

/-- n = 4785319 (mod 8388608): B = 5512687570 (mod 9663676416), clock 30, endpoint 221005757 + 387420489 z. -/
def route456 : Chain :=
  ⟨⟨5512687570, 9663676416⟩, 30, [], 30⟩

theorem line456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5512687570 9663676416 :=
  path (face J) hinv route456 (by decide +kernel)

/-- n = 4786706 (mod 8388608): B = 5514285394 (mod 9663676416), clock 30, endpoint 5968884971 + 10460353203 z. -/
def route457 : Chain :=
  ⟨⟨5514285394, 9663676416⟩, 30, [], 30⟩

theorem line457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5514285394 9663676416 :=
  path (face J) hinv route457 (by decide +kernel)

/-- n = 4787001 (mod 8388608): B = 5514625234 (mod 9663676416), clock 30, endpoint 24564827 + 43046721 z. -/
def route458 : Chain :=
  ⟨⟨5514625234, 9663676416⟩, 30, [], 30⟩

theorem line458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5514625234 9663676416 :=
  path (face J) hinv route458 (by decide +kernel)

/-- n = 4787023 (mod 8388608): B = 5514650578 (mod 9663676416), clock 30, endpoint 73694819 + 129140163 z. -/
def route459 : Chain :=
  ⟨⟨5514650578, 9663676416⟩, 30, [], 30⟩

theorem line459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5514650578 9663676416 :=
  path (face J) hinv route459 (by decide +kernel)

/-- n = 4787223 (mod 8388608): B = 5514880978 (mod 9663676416), clock 30, endpoint 663281075 + 1162261467 z. -/
def route460 : Chain :=
  ⟨⟨5514880978, 9663676416⟩, 30, [], 30⟩

theorem line460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5514880978 9663676416 :=
  path (face J) hinv route460 (by decide +kernel)

/-- n = 4787535 (mod 8388608): B = 5515240402 (mod 9663676416), clock 30, endpoint 663324302 + 1162261467 z. -/
def route461 : Chain :=
  ⟨⟨5515240402, 9663676416⟩, 30, [], 30⟩

theorem line461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5515240402 9663676416 :=
  path (face J) hinv route461 (by decide +kernel)

/-- n = 4787911 (mod 8388608): B = 5515673554 (mod 9663676416), clock 30, endpoint 221125466 + 387420489 z. -/
def route462 : Chain :=
  ⟨⟨5515673554, 9663676416⟩, 30, [], 30⟩

theorem line462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5515673554 9663676416 :=
  path (face J) hinv route462 (by decide +kernel)

/-- n = 4788071 (mod 8388608): B = 5515857874 (mod 9663676416), clock 30, endpoint 17911761275 + 31381059609 z. -/
def route463 : Chain :=
  ⟨⟨5515857874, 9663676416⟩, 30, [], 30⟩

theorem line463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5515857874 9663676416 :=
  path (face J) hinv route463 (by decide +kernel)

/-- n = 4788997 (mod 8388608): B = 5516924626 (mod 9663676416), clock 30, endpoint 221175623 + 387420489 z. -/
def route464 : Chain :=
  ⟨⟨5516924626, 9663676416⟩, 30, [], 30⟩

theorem line464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5516924626 9663676416 :=
  path (face J) hinv route464 (by decide +kernel)

/-- n = 4789075 (mod 8388608): B = 5517014482 (mod 9663676416), clock 30, endpoint 73726409 + 129140163 z. -/
def route465 : Chain :=
  ⟨⟨5517014482, 9663676416⟩, 30, [], 30⟩

theorem line465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5517014482 9663676416 :=
  path (face J) hinv route465 (by decide +kernel)

/-- n = 4789491 (mod 8388608): B = 5517493714 (mod 9663676416), clock 30, endpoint 663595310 + 1162261467 z. -/
def route466 : Chain :=
  ⟨⟨5517493714, 9663676416⟩, 30, [], 30⟩

theorem line466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5517493714 9663676416 :=
  path (face J) hinv route466 (by decide +kernel)

/-- n = 4789636 (mod 8388608): B = 5517660754 (mod 9663676416), clock 30, endpoint 221205134 + 387420489 z. -/
def route467 : Chain :=
  ⟨⟨5517660754, 9663676416⟩, 30, [], 30⟩

theorem line467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5517660754 9663676416 :=
  path (face J) hinv route467 (by decide +kernel)

/-- n = 4789669 (mod 8388608): B = 5517698770 (mod 9663676416), clock 30, endpoint 73735553 + 129140163 z. -/
def route468 : Chain :=
  ⟨⟨5517698770, 9663676416⟩, 30, [], 30⟩

theorem line468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5517698770 9663676416 :=
  path (face J) hinv route468 (by decide +kernel)

/-- n = 4789701 (mod 8388608): B = 5517735634 (mod 9663676416), clock 30, endpoint 663624407 + 1162261467 z. -/
def route469 : Chain :=
  ⟨⟨5517735634, 9663676416⟩, 30, [], 30⟩

theorem line469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5517735634 9663676416 :=
  path (face J) hinv route469 (by decide +kernel)

/-- n = 4789895 (mod 8388608): B = 5517959122 (mod 9663676416), clock 30, endpoint 1990953857 + 3486784401 z. -/
def route470 : Chain :=
  ⟨⟨5517959122, 9663676416⟩, 30, [], 30⟩

theorem line470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5517959122 9663676416 :=
  path (face J) hinv route470 (by decide +kernel)

/-- n = 4790467 (mod 8388608): B = 5518618066 (mod 9663676416), clock 30, endpoint 73747838 + 129140163 z. -/
def route471 : Chain :=
  ⟨⟨5518618066, 9663676416⟩, 30, [], 30⟩

theorem line471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5518618066 9663676416 :=
  path (face J) hinv route471 (by decide +kernel)

/-- n = 4790479 (mod 8388608): B = 5518631890 (mod 9663676416), clock 30, endpoint 221244068 + 387420489 z. -/
def route472 : Chain :=
  ⟨⟨5518631890, 9663676416⟩, 30, [], 30⟩

theorem line472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5518631890 9663676416 :=
  path (face J) hinv route472 (by decide +kernel)

/-- n = 4790518 (mod 8388608): B = 5518676818 (mod 9663676416), clock 30, endpoint 221245868 + 387420489 z. -/
def route473 : Chain :=
  ⟨⟨5518676818, 9663676416⟩, 30, [], 30⟩

theorem line473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5518676818 9663676416 :=
  path (face J) hinv route473 (by decide +kernel)

/-- n = 4790702 (mod 8388608): B = 5518888786 (mod 9663676416), clock 30, endpoint 663763097 + 1162261467 z. -/
def route474 : Chain :=
  ⟨⟨5518888786, 9663676416⟩, 30, [], 30⟩

theorem line474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5518888786 9663676416 :=
  path (face J) hinv route474 (by decide +kernel)

/-- n = 4790838 (mod 8388608): B = 5519045458 (mod 9663676416), clock 30, endpoint 663781940 + 1162261467 z. -/
def route475 : Chain :=
  ⟨⟨5519045458, 9663676416⟩, 30, [], 30⟩

theorem line475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5519045458 9663676416 :=
  path (face J) hinv route475 (by decide +kernel)

/-- n = 4791338 (mod 8388608): B = 5519621458 (mod 9663676416), clock 30, endpoint 663851216 + 1162261467 z. -/
def route476 : Chain :=
  ⟨⟨5519621458, 9663676416⟩, 30, [], 30⟩

theorem line476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5519621458 9663676416 :=
  path (face J) hinv route476 (by decide +kernel)

/-- n = 4791493 (mod 8388608): B = 5519800018 (mod 9663676416), clock 30, endpoint 73763633 + 129140163 z. -/
def route477 : Chain :=
  ⟨⟨5519800018, 9663676416⟩, 30, [], 30⟩

theorem line477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5519800018 9663676416 :=
  path (face J) hinv route477 (by decide +kernel)

/-- n = 4791544 (mod 8388608): B = 5519858770 (mod 9663676416), clock 30, endpoint 221293253 + 387420489 z. -/
def route478 : Chain :=
  ⟨⟨5519858770, 9663676416⟩, 30, [], 30⟩

theorem line478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5519858770 9663676416 :=
  path (face J) hinv route478 (by decide +kernel)

/-- n = 4792042 (mod 8388608): B = 5520432466 (mod 9663676416), clock 30, endpoint 663948758 + 1162261467 z. -/
def route479 : Chain :=
  ⟨⟨5520432466, 9663676416⟩, 30, [], 30⟩

theorem line479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5520432466 9663676416 :=
  path (face J) hinv route479 (by decide +kernel)

/-- n = 4792063 (mod 8388608): B = 5520456658 (mod 9663676416), clock 30, endpoint 73772408 + 129140163 z. -/
def route480 : Chain :=
  ⟨⟨5520456658, 9663676416⟩, 30, [], 30⟩

theorem line480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5520456658 9663676416 :=
  path (face J) hinv route480 (by decide +kernel)

/-- n = 4792136 (mod 8388608): B = 5520540754 (mod 9663676416), clock 30, endpoint 663961781 + 1162261467 z. -/
def route481 : Chain :=
  ⟨⟨5520540754, 9663676416⟩, 30, [], 30⟩

theorem line481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5520540754 9663676416 :=
  path (face J) hinv route481 (by decide +kernel)

/-- n = 4792175 (mod 8388608): B = 5520585682 (mod 9663676416), clock 30, endpoint 1991901557 + 3486784401 z. -/
def route482 : Chain :=
  ⟨⟨5520585682, 9663676416⟩, 30, [], 30⟩

theorem line482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5520585682 9663676416 :=
  path (face J) hinv route482 (by decide +kernel)

/-- n = 4792304 (mod 8388608): B = 5520734290 (mod 9663676416), clock 30, endpoint 221328353 + 387420489 z. -/
def route483 : Chain :=
  ⟨⟨5520734290, 9663676416⟩, 30, [], 30⟩

theorem line483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5520734290 9663676416 :=
  path (face J) hinv route483 (by decide +kernel)

/-- n = 4793174 (mod 8388608): B = 5521736530 (mod 9663676416), clock 30, endpoint 664105598 + 1162261467 z. -/
def route484 : Chain :=
  ⟨⟨5521736530, 9663676416⟩, 30, [], 30⟩

theorem line484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5521736530 9663676416 :=
  path (face J) hinv route484 (by decide +kernel)

/-- n = 4793395 (mod 8388608): B = 5521991122 (mod 9663676416), clock 30, endpoint 664136219 + 1162261467 z. -/
def route485 : Chain :=
  ⟨⟨5521991122, 9663676416⟩, 30, [], 30⟩

theorem line485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5521991122 9663676416 :=
  path (face J) hinv route485 (by decide +kernel)

/-- n = 4794792 (mod 8388608): B = 5523600466 (mod 9663676416), clock 30, endpoint 73814420 + 129140163 z. -/
def route486 : Chain :=
  ⟨⟨5523600466, 9663676416⟩, 30, [], 30⟩

theorem line486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5523600466 9663676416 :=
  path (face J) hinv route486 (by decide +kernel)

/-- n = 4795118 (mod 8388608): B = 5523976018 (mod 9663676416), clock 30, endpoint 664374944 + 1162261467 z. -/
def route487 : Chain :=
  ⟨⟨5523976018, 9663676416⟩, 30, [], 30⟩

theorem line487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5523976018 9663676416 :=
  path (face J) hinv route487 (by decide +kernel)

/-- n = 4795224 (mod 8388608): B = 5524098130 (mod 9663676416), clock 30, endpoint 73821071 + 129140163 z. -/
def route488 : Chain :=
  ⟨⟨5524098130, 9663676416⟩, 30, [], 30⟩

theorem line488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5524098130 9663676416 :=
  path (face J) hinv route488 (by decide +kernel)

/-- n = 4795384 (mod 8388608): B = 5524282450 (mod 9663676416), clock 30, endpoint 664411799 + 1162261467 z. -/
def route489 : Chain :=
  ⟨⟨5524282450, 9663676416⟩, 30, [], 30⟩

theorem line489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5524282450 9663676416 :=
  path (face J) hinv route489 (by decide +kernel)

/-- n = 4795406 (mod 8388608): B = 5524307794 (mod 9663676416), clock 30, endpoint 664414847 + 1162261467 z. -/
def route490 : Chain :=
  ⟨⟨5524307794, 9663676416⟩, 30, [], 30⟩

theorem line490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5524307794 9663676416 :=
  path (face J) hinv route490 (by decide +kernel)

/-- n = 4796046 (mod 8388608): B = 5525045074 (mod 9663676416), clock 30, endpoint 73833725 + 129140163 z. -/
def route491 : Chain :=
  ⟨⟨5525045074, 9663676416⟩, 30, [], 30⟩

theorem line491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5525045074 9663676416 :=
  path (face J) hinv route491 (by decide +kernel)

/-- n = 4796400 (mod 8388608): B = 5525452882 (mod 9663676416), clock 30, endpoint 221517524 + 387420489 z. -/
def route492 : Chain :=
  ⟨⟨5525452882, 9663676416⟩, 30, [], 30⟩

theorem line492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5525452882 9663676416 :=
  path (face J) hinv route492 (by decide +kernel)

/-- n = 4796671 (mod 8388608): B = 5525765074 (mod 9663676416), clock 30, endpoint 5981311046 + 10460353203 z. -/
def route493 : Chain :=
  ⟨⟨5525765074, 9663676416⟩, 30, [], 30⟩

theorem line493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5525765074 9663676416 :=
  path (face J) hinv route493 (by decide +kernel)

/-- n = 4797250 (mod 8388608): B = 5526432082 (mod 9663676416), clock 30, endpoint 1994011013 + 3486784401 z. -/
def route494 : Chain :=
  ⟨⟨5526432082, 9663676416⟩, 30, [], 30⟩

theorem line494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5526432082 9663676416 :=
  path (face J) hinv route494 (by decide +kernel)

/-- n = 4797478 (mod 8388608): B = 5526694738 (mod 9663676416), clock 30, endpoint 1994105783 + 3486784401 z. -/
def route495 : Chain :=
  ⟨⟨5526694738, 9663676416⟩, 30, [], 30⟩

theorem line495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5526694738 9663676416 :=
  path (face J) hinv route495 (by decide +kernel)

/-- n = 4797640 (mod 8388608): B = 5526881362 (mod 9663676416), clock 30, endpoint 1994173121 + 3486784401 z. -/
def route496 : Chain :=
  ⟨⟨5526881362, 9663676416⟩, 30, [], 30⟩

theorem line496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5526881362 9663676416 :=
  path (face J) hinv route496 (by decide +kernel)

/-- n = 4797680 (mod 8388608): B = 5526927442 (mod 9663676416), clock 30, endpoint 73858880 + 129140163 z. -/
def route497 : Chain :=
  ⟨⟨5526927442, 9663676416⟩, 30, [], 30⟩

theorem line497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5526927442 9663676416 :=
  path (face J) hinv route497 (by decide +kernel)

/-- n = 4797937 (mod 8388608): B = 5527223506 (mod 9663676416), clock 30, endpoint 664765523 + 1162261467 z. -/
def route498 : Chain :=
  ⟨⟨5527223506, 9663676416⟩, 30, [], 30⟩

theorem line498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5527223506 9663676416 :=
  path (face J) hinv route498 (by decide +kernel)

/-- n = 4798293 (mod 8388608): B = 5527633618 (mod 9663676416), clock 30, endpoint 221604950 + 387420489 z. -/
def route499 : Chain :=
  ⟨⟨5527633618, 9663676416⟩, 30, [], 30⟩

theorem line499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5527633618 9663676416 :=
  path (face J) hinv route499 (by decide +kernel)

/-- n = 4798376 (mod 8388608): B = 5527729234 (mod 9663676416), clock 30, endpoint 664826348 + 1162261467 z. -/
def route500 : Chain :=
  ⟨⟨5527729234, 9663676416⟩, 30, [], 30⟩

theorem line500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5527729234 9663676416 :=
  path (face J) hinv route500 (by decide +kernel)

/-- n = 4798574 (mod 8388608): B = 5527957330 (mod 9663676416), clock 30, endpoint 1994561342 + 3486784401 z. -/
def route501 : Chain :=
  ⟨⟨5527957330, 9663676416⟩, 30, [], 30⟩

theorem line501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5527957330 9663676416 :=
  path (face J) hinv route501 (by decide +kernel)

/-- n = 4798833 (mod 8388608): B = 5528255698 (mod 9663676416), clock 30, endpoint 221629889 + 387420489 z. -/
def route502 : Chain :=
  ⟨⟨5528255698, 9663676416⟩, 30, [], 30⟩

theorem line502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5528255698 9663676416 :=
  path (face J) hinv route502 (by decide +kernel)

/-- n = 4798863 (mod 8388608): B = 5528290258 (mod 9663676416), clock 30, endpoint 221631275 + 387420489 z. -/
def route503 : Chain :=
  ⟨⟨5528290258, 9663676416⟩, 30, [], 30⟩

theorem line503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5528290258 9663676416 :=
  path (face J) hinv route503 (by decide +kernel)

/-- n = 4799580 (mod 8388608): B = 5529116242 (mod 9663676416), clock 30, endpoint 73888130 + 129140163 z. -/
def route504 : Chain :=
  ⟨⟨5529116242, 9663676416⟩, 30, [], 30⟩

theorem line504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5529116242 9663676416 :=
  path (face J) hinv route504 (by decide +kernel)

/-- n = 4799661 (mod 8388608): B = 5529209554 (mod 9663676416), clock 30, endpoint 221668130 + 387420489 z. -/
def route505 : Chain :=
  ⟨⟨5529209554, 9663676416⟩, 30, [], 30⟩

theorem line505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5529209554 9663676416 :=
  path (face J) hinv route505 (by decide +kernel)

/-- n = 4799857 (mod 8388608): B = 5529435346 (mod 9663676416), clock 30, endpoint 1995094631 + 3486784401 z. -/
def route506 : Chain :=
  ⟨⟨5529435346, 9663676416⟩, 30, [], 30⟩

theorem line506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5529435346 9663676416 :=
  path (face J) hinv route506 (by decide +kernel)

/-- n = 4799870 (mod 8388608): B = 5529450322 (mod 9663676416), clock 30, endpoint 665033348 + 1162261467 z. -/
def route507 : Chain :=
  ⟨⟨5529450322, 9663676416⟩, 30, [], 30⟩

theorem line507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5529450322 9663676416 :=
  path (face J) hinv route507 (by decide +kernel)

/-- n = 4799886 (mod 8388608): B = 5529468754 (mod 9663676416), clock 30, endpoint 665035562 + 1162261467 z. -/
def route508 : Chain :=
  ⟨⟨5529468754, 9663676416⟩, 30, [], 30⟩

theorem line508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5529468754 9663676416 :=
  path (face J) hinv route508 (by decide +kernel)

/-- n = 4800467 (mod 8388608): B = 5530138066 (mod 9663676416), clock 30, endpoint 221705354 + 387420489 z. -/
def route509 : Chain :=
  ⟨⟨5530138066, 9663676416⟩, 30, [], 30⟩

theorem line509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5530138066 9663676416 :=
  path (face J) hinv route509 (by decide +kernel)

/-- n = 4800760 (mod 8388608): B = 5530475602 (mod 9663676416), clock 30, endpoint 665156657 + 1162261467 z. -/
def route510 : Chain :=
  ⟨⟨5530475602, 9663676416⟩, 30, [], 30⟩

theorem line510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5530475602 9663676416 :=
  path (face J) hinv route510 (by decide +kernel)

/-- n = 4800847 (mod 8388608): B = 5530575826 (mod 9663676416), clock 30, endpoint 221722904 + 387420489 z. -/
def route511 : Chain :=
  ⟨⟨5530575826, 9663676416⟩, 30, [], 30⟩

theorem line511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5530575826 9663676416 :=
  path (face J) hinv route511 (by decide +kernel)

/-- n = 4801265 (mod 8388608): B = 5531057362 (mod 9663676416), clock 30, endpoint 221742209 + 387420489 z. -/
def route512 : Chain :=
  ⟨⟨5531057362, 9663676416⟩, 30, [], 30⟩

theorem line512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5531057362 9663676416 :=
  path (face J) hinv route512 (by decide +kernel)

/-- n = 4801351 (mod 8388608): B = 5531156434 (mod 9663676416), clock 30, endpoint 24638465 + 43046721 z. -/
def route513 : Chain :=
  ⟨⟨5531156434, 9663676416⟩, 30, [], 30⟩

theorem line513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5531156434 9663676416 :=
  path (face J) hinv route513 (by decide +kernel)

/-- n = 4801383 (mod 8388608): B = 5531193298 (mod 9663676416), clock 30, endpoint 665242976 + 1162261467 z. -/
def route514 : Chain :=
  ⟨⟨5531193298, 9663676416⟩, 30, [], 30⟩

theorem line514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5531193298 9663676416 :=
  path (face J) hinv route514 (by decide +kernel)

/-- n = 4801455 (mod 8388608): B = 5531276242 (mod 9663676416), clock 30, endpoint 221750984 + 387420489 z. -/
def route515 : Chain :=
  ⟨⟨5531276242, 9663676416⟩, 30, [], 30⟩

theorem line515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5531276242 9663676416 :=
  path (face J) hinv route515 (by decide +kernel)

/-- n = 4801586 (mod 8388608): B = 5531427154 (mod 9663676416), clock 30, endpoint 665271101 + 1162261467 z. -/
def route516 : Chain :=
  ⟨⟨5531427154, 9663676416⟩, 30, [], 30⟩

theorem line516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5531427154 9663676416 :=
  path (face J) hinv route516 (by decide +kernel)

/-- n = 4802171 (mod 8388608): B = 5532101074 (mod 9663676416), clock 30, endpoint 73928018 + 129140163 z. -/
def route517 : Chain :=
  ⟨⟨5532101074, 9663676416⟩, 30, [], 30⟩

theorem line517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5532101074 9663676416 :=
  path (face J) hinv route517 (by decide +kernel)

/-- n = 4802846 (mod 8388608): B = 5532878674 (mod 9663676416), clock 30, endpoint 221815226 + 387420489 z. -/
def route518 : Chain :=
  ⟨⟨5532878674, 9663676416⟩, 30, [], 30⟩

theorem line518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5532878674 9663676416 :=
  path (face J) hinv route518 (by decide +kernel)

/-- n = 4802879 (mod 8388608): B = 5532916690 (mod 9663676416), clock 30, endpoint 73938917 + 129140163 z. -/
def route519 : Chain :=
  ⟨⟨5532916690, 9663676416⟩, 30, [], 30⟩

theorem line519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5532916690 9663676416 :=
  path (face J) hinv route519 (by decide +kernel)

/-- n = 4803183 (mod 8388608): B = 5533266898 (mod 9663676416), clock 30, endpoint 73943597 + 129140163 z. -/
def route520 : Chain :=
  ⟨⟨5533266898, 9663676416⟩, 30, [], 30⟩

theorem line520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5533266898 9663676416 :=
  path (face J) hinv route520 (by decide +kernel)

/-- n = 4804259 (mod 8388608): B = 5534506450 (mod 9663676416), clock 30, endpoint 221880485 + 387420489 z. -/
def route521 : Chain :=
  ⟨⟨5534506450, 9663676416⟩, 30, [], 30⟩

theorem line521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5534506450 9663676416 :=
  path (face J) hinv route521 (by decide +kernel)

/-- n = 4804393 (mod 8388608): B = 5534660818 (mod 9663676416), clock 30, endpoint 665660018 + 1162261467 z. -/
def route522 : Chain :=
  ⟨⟨5534660818, 9663676416⟩, 30, [], 30⟩

theorem line522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5534660818 9663676416 :=
  path (face J) hinv route522 (by decide +kernel)

/-- n = 4804398 (mod 8388608): B = 5534666578 (mod 9663676416), clock 30, endpoint 1996982129 + 3486784401 z. -/
def route523 : Chain :=
  ⟨⟨5534666578, 9663676416⟩, 30, [], 30⟩

theorem line523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5534666578 9663676416 :=
  path (face J) hinv route523 (by decide +kernel)

/-- n = 4804885 (mod 8388608): B = 5535227602 (mod 9663676416), clock 30, endpoint 24656600 + 43046721 z. -/
def route524 : Chain :=
  ⟨⟨5535227602, 9663676416⟩, 30, [], 30⟩

theorem line524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5535227602 9663676416 :=
  path (face J) hinv route524 (by decide +kernel)

/-- n = 4804931 (mod 8388608): B = 5535280594 (mod 9663676416), clock 30, endpoint 73970507 + 129140163 z. -/
def route525 : Chain :=
  ⟨⟨5535280594, 9663676416⟩, 30, [], 30⟩

theorem line525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5535280594 9663676416 :=
  path (face J) hinv route525 (by decide +kernel)

/-- n = 4804936 (mod 8388608): B = 5535286354 (mod 9663676416), clock 30, endpoint 221911751 + 387420489 z. -/
def route526 : Chain :=
  ⟨⟨5535286354, 9663676416⟩, 30, [], 30⟩

theorem line526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5535286354 9663676416 :=
  path (face J) hinv route526 (by decide +kernel)

/-- n = 4805843 (mod 8388608): B = 5536331218 (mod 9663676416), clock 30, endpoint 73984547 + 129140163 z. -/
def route527 : Chain :=
  ⟨⟨5536331218, 9663676416⟩, 30, [], 30⟩

theorem line527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5536331218 9663676416 :=
  path (face J) hinv route527 (by decide +kernel)

/-- n = 4806078 (mod 8388608): B = 5536601938 (mod 9663676416), clock 30, endpoint 665893478 + 1162261467 z. -/
def route528 : Chain :=
  ⟨⟨5536601938, 9663676416⟩, 30, [], 30⟩

theorem line528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5536601938 9663676416 :=
  path (face J) hinv route528 (by decide +kernel)

/-- n = 4806617 (mod 8388608): B = 5537222866 (mod 9663676416), clock 30, endpoint 73996463 + 129140163 z. -/
def route529 : Chain :=
  ⟨⟨5537222866, 9663676416⟩, 30, [], 30⟩

theorem line529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5537222866 9663676416 :=
  path (face J) hinv route529 (by decide +kernel)

/-- n = 4806950 (mod 8388608): B = 5537606482 (mod 9663676416), clock 30, endpoint 222004766 + 387420489 z. -/
def route530 : Chain :=
  ⟨⟨5537606482, 9663676416⟩, 30, [], 30⟩

theorem line530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5537606482 9663676416 :=
  path (face J) hinv route530 (by decide +kernel)

/-- n = 4807223 (mod 8388608): B = 5537920978 (mod 9663676416), clock 30, endpoint 222017375 + 387420489 z. -/
def route531 : Chain :=
  ⟨⟨5537920978, 9663676416⟩, 30, [], 30⟩

theorem line531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5537920978 9663676416 :=
  path (face J) hinv route531 (by decide +kernel)

/-- n = 4807325 (mod 8388608): B = 5538038482 (mod 9663676416), clock 30, endpoint 74007362 + 129140163 z. -/
def route532 : Chain :=
  ⟨⟨5538038482, 9663676416⟩, 30, [], 30⟩

theorem line532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5538038482 9663676416 :=
  path (face J) hinv route532 (by decide +kernel)

/-- n = 4807507 (mod 8388608): B = 5538248146 (mod 9663676416), clock 30, endpoint 24670055 + 43046721 z. -/
def route533 : Chain :=
  ⟨⟨5538248146, 9663676416⟩, 30, [], 30⟩

theorem line533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5538248146 9663676416 :=
  path (face J) hinv route533 (by decide +kernel)

/-- n = 4807665 (mod 8388608): B = 5538430162 (mod 9663676416), clock 30, endpoint 1998340085 + 3486784401 z. -/
def route534 : Chain :=
  ⟨⟨5538430162, 9663676416⟩, 30, [], 30⟩

theorem line534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5538430162 9663676416 :=
  path (face J) hinv route534 (by decide +kernel)

/-- n = 4807679 (mod 8388608): B = 5538446290 (mod 9663676416), clock 30, endpoint 222038435 + 387420489 z. -/
def route535 : Chain :=
  ⟨⟨5538446290, 9663676416⟩, 30, [], 30⟩

theorem line535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5538446290 9663676416 :=
  path (face J) hinv route535 (by decide +kernel)

/-- n = 4808123 (mod 8388608): B = 5538957778 (mod 9663676416), clock 30, endpoint 74019647 + 129140163 z. -/
def route536 : Chain :=
  ⟨⟨5538957778, 9663676416⟩, 30, [], 30⟩

theorem line536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5538957778 9663676416 :=
  path (face J) hinv route536 (by decide +kernel)

/-- n = 4808318 (mod 8388608): B = 5539182418 (mod 9663676416), clock 30, endpoint 222067946 + 387420489 z. -/
def route537 : Chain :=
  ⟨⟨5539182418, 9663676416⟩, 30, [], 30⟩

theorem line537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5539182418 9663676416 :=
  path (face J) hinv route537 (by decide +kernel)

/-- n = 4808424 (mod 8388608): B = 5539304530 (mod 9663676416), clock 30, endpoint 666218522 + 1162261467 z. -/
def route538 : Chain :=
  ⟨⟨5539304530, 9663676416⟩, 30, [], 30⟩

theorem line538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5539304530 9663676416 :=
  path (face J) hinv route538 (by decide +kernel)

/-- n = 4808432 (mod 8388608): B = 5539313746 (mod 9663676416), clock 30, endpoint 222073211 + 387420489 z. -/
def route539 : Chain :=
  ⟨⟨5539313746, 9663676416⟩, 30, [], 30⟩

theorem line539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5539313746 9663676416 :=
  path (face J) hinv route539 (by decide +kernel)

/-- n = 4808558 (mod 8388608): B = 5539458898 (mod 9663676416), clock 30, endpoint 666237089 + 1162261467 z. -/
def route540 : Chain :=
  ⟨⟨5539458898, 9663676416⟩, 30, [], 30⟩

theorem line540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5539458898 9663676416 :=
  path (face J) hinv route540 (by decide +kernel)

/-- n = 4809187 (mod 8388608): B = 5540183506 (mod 9663676416), clock 30, endpoint 74036027 + 129140163 z. -/
def route541 : Chain :=
  ⟨⟨5540183506, 9663676416⟩, 30, [], 30⟩

theorem line541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5540183506 9663676416 :=
  path (face J) hinv route541 (by decide +kernel)

/-- n = 4809470 (mod 8388608): B = 5540509522 (mod 9663676416), clock 30, endpoint 666363449 + 1162261467 z. -/
def route542 : Chain :=
  ⟨⟨5540509522, 9663676416⟩, 30, [], 30⟩

theorem line542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5540509522 9663676416 :=
  path (face J) hinv route542 (by decide +kernel)

/-- n = 4809559 (mod 8388608): B = 5540612050 (mod 9663676416), clock 30, endpoint 666375779 + 1162261467 z. -/
def route543 : Chain :=
  ⟨⟨5540612050, 9663676416⟩, 30, [], 30⟩

theorem line543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5540612050 9663676416 :=
  path (face J) hinv route543 (by decide +kernel)

/-- n = 4810570 (mod 8388608): B = 5541776722 (mod 9663676416), clock 30, endpoint 666515855 + 1162261467 z. -/
def route544 : Chain :=
  ⟨⟨5541776722, 9663676416⟩, 30, [], 30⟩

theorem line544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5541776722 9663676416 :=
  path (face J) hinv route544 (by decide +kernel)

/-- n = 4811054 (mod 8388608): B = 5542334290 (mod 9663676416), clock 30, endpoint 5999246228 + 10460353203 z. -/
def route545 : Chain :=
  ⟨⟨5542334290, 9663676416⟩, 30, [], 30⟩

theorem line545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5542334290 9663676416 :=
  path (face J) hinv route545 (by decide +kernel)

/-- n = 4811154 (mod 8388608): B = 5542449490 (mod 9663676416), clock 30, endpoint 1999790309 + 3486784401 z. -/
def route546 : Chain :=
  ⟨⟨5542449490, 9663676416⟩, 30, [], 30⟩

theorem line546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5542449490 9663676416 :=
  path (face J) hinv route546 (by decide +kernel)

/-- n = 4811178 (mod 8388608): B = 5542477138 (mod 9663676416), clock 30, endpoint 666600095 + 1162261467 z. -/
def route547 : Chain :=
  ⟨⟨5542477138, 9663676416⟩, 30, [], 30⟩

theorem line547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5542477138 9663676416 :=
  path (face J) hinv route547 (by decide +kernel)

/-- n = 4811199 (mod 8388608): B = 5542501330 (mod 9663676416), clock 30, endpoint 222201002 + 387420489 z. -/
def route548 : Chain :=
  ⟨⟨5542501330, 9663676416⟩, 30, [], 30⟩

theorem line548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5542501330 9663676416 :=
  path (face J) hinv route548 (by decide +kernel)

/-- n = 4811200 (mod 8388608): B = 5542502482 (mod 9663676416), clock 30, endpoint 666603143 + 1162261467 z. -/
def route549 : Chain :=
  ⟨⟨5542502482, 9663676416⟩, 30, [], 30⟩

theorem line549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5542502482 9663676416 :=
  path (face J) hinv route549 (by decide +kernel)

/-- n = 4811730 (mod 8388608): B = 5543113042 (mod 9663676416), clock 30, endpoint 2000029727 + 3486784401 z. -/
def route550 : Chain :=
  ⟨⟨5543113042, 9663676416⟩, 30, [], 30⟩

theorem line550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5543113042 9663676416 :=
  path (face J) hinv route550 (by decide +kernel)

/-- n = 4811768 (mod 8388608): B = 5543156818 (mod 9663676416), clock 30, endpoint 2000045522 + 3486784401 z. -/
def route551 : Chain :=
  ⟨⟨5543156818, 9663676416⟩, 30, [], 30⟩

theorem line551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5543156818 9663676416 :=
  path (face J) hinv route551 (by decide +kernel)

/-- n = 4812189 (mod 8388608): B = 5543641810 (mod 9663676416), clock 30, endpoint 74082242 + 129140163 z. -/
def route552 : Chain :=
  ⟨⟨5543641810, 9663676416⟩, 30, [], 30⟩

theorem line552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5543641810 9663676416 :=
  path (face J) hinv route552 (by decide +kernel)

/-- n = 4812334 (mod 8388608): B = 5543808850 (mod 9663676416), clock 30, endpoint 74084474 + 129140163 z. -/
def route553 : Chain :=
  ⟨⟨5543808850, 9663676416⟩, 30, [], 30⟩

theorem line553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5543808850 9663676416 :=
  path (face J) hinv route553 (by decide +kernel)

/-- n = 4812408 (mod 8388608): B = 5543894098 (mod 9663676416), clock 30, endpoint 2000311544 + 3486784401 z. -/
def route554 : Chain :=
  ⟨⟨5543894098, 9663676416⟩, 30, [], 30⟩

theorem line554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5543894098 9663676416 :=
  path (face J) hinv route554 (by decide +kernel)

/-- n = 4812529 (mod 8388608): B = 5544033490 (mod 9663676416), clock 30, endpoint 222262427 + 387420489 z. -/
def route555 : Chain :=
  ⟨⟨5544033490, 9663676416⟩, 30, [], 30⟩

theorem line555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5544033490 9663676416 :=
  path (face J) hinv route555 (by decide +kernel)

/-- n = 4812688 (mod 8388608): B = 5544216658 (mod 9663676416), clock 30, endpoint 222269771 + 387420489 z. -/
def route556 : Chain :=
  ⟨⟨5544216658, 9663676416⟩, 30, [], 30⟩

theorem line556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5544216658 9663676416 :=
  path (face J) hinv route556 (by decide +kernel)

/-- n = 4813360 (mod 8388608): B = 5544990802 (mod 9663676416), clock 30, endpoint 74100269 + 129140163 z. -/
def route557 : Chain :=
  ⟨⟨5544990802, 9663676416⟩, 30, [], 30⟩

theorem line557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5544990802 9663676416 :=
  path (face J) hinv route557 (by decide +kernel)

/-- n = 4813555 (mod 8388608): B = 5545215442 (mod 9663676416), clock 30, endpoint 222309812 + 387420489 z. -/
def route558 : Chain :=
  ⟨⟨5545215442, 9663676416⟩, 30, [], 30⟩

theorem line558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5545215442 9663676416 :=
  path (face J) hinv route558 (by decide +kernel)

/-- n = 4814008 (mod 8388608): B = 5545737298 (mod 9663676416), clock 30, endpoint 666992198 + 1162261467 z. -/
def route559 : Chain :=
  ⟨⟨5545737298, 9663676416⟩, 30, [], 30⟩

theorem line559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5545737298 9663676416 :=
  path (face J) hinv route559 (by decide +kernel)

/-- n = 4814695 (mod 8388608): B = 5546528722 (mod 9663676416), clock 30, endpoint 222362462 + 387420489 z. -/
def route560 : Chain :=
  ⟨⟨5546528722, 9663676416⟩, 30, [], 30⟩

theorem line560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5546528722 9663676416 :=
  path (face J) hinv route560 (by decide +kernel)

/-- n = 4815121 (mod 8388608): B = 5547019474 (mod 9663676416), clock 30, endpoint 222382136 + 387420489 z. -/
def route561 : Chain :=
  ⟨⟨5547019474, 9663676416⟩, 30, [], 30⟩

theorem line561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5547019474 9663676416 :=
  path (face J) hinv route561 (by decide +kernel)

/-- n = 4815642 (mod 8388608): B = 5547619666 (mod 9663676416), clock 30, endpoint 667218593 + 1162261467 z. -/
def route562 : Chain :=
  ⟨⟨5547619666, 9663676416⟩, 30, [], 30⟩

theorem line562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5547619666 9663676416 :=
  path (face J) hinv route562 (by decide +kernel)

/-- n = 4815657 (mod 8388608): B = 5547636946 (mod 9663676416), clock 30, endpoint 667220672 + 1162261467 z. -/
def route563 : Chain :=
  ⟨⟨5547636946, 9663676416⟩, 30, [], 30⟩

theorem line563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5547636946 9663676416 :=
  path (face J) hinv route563 (by decide +kernel)

/-- n = 4815697 (mod 8388608): B = 5547683026 (mod 9663676416), clock 30, endpoint 667226213 + 1162261467 z. -/
def route564 : Chain :=
  ⟨⟨5547683026, 9663676416⟩, 30, [], 30⟩

theorem line564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5547683026 9663676416 :=
  path (face J) hinv route564 (by decide +kernel)

/-- n = 4815723 (mod 8388608): B = 5547712978 (mod 9663676416), clock 30, endpoint 74136647 + 129140163 z. -/
def route565 : Chain :=
  ⟨⟨5547712978, 9663676416⟩, 30, [], 30⟩

theorem line565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5547712978 9663676416 :=
  path (face J) hinv route565 (by decide +kernel)

/-- n = 4815832 (mod 8388608): B = 5547838546 (mod 9663676416), clock 30, endpoint 667244918 + 1162261467 z. -/
def route566 : Chain :=
  ⟨⟨5547838546, 9663676416⟩, 30, [], 30⟩

theorem line566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5547838546 9663676416 :=
  path (face J) hinv route566 (by decide +kernel)

/-- n = 4815881 (mod 8388608): B = 5547894994 (mod 9663676416), clock 30, endpoint 222417236 + 387420489 z. -/
def route567 : Chain :=
  ⟨⟨5547894994, 9663676416⟩, 30, [], 30⟩

theorem line567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5547894994 9663676416 :=
  path (face J) hinv route567 (by decide +kernel)

/-- n = 4815999 (mod 8388608): B = 5548030930 (mod 9663676416), clock 30, endpoint 667268057 + 1162261467 z. -/
def route568 : Chain :=
  ⟨⟨5548030930, 9663676416⟩, 30, [], 30⟩

theorem line568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5548030930 9663676416 :=
  path (face J) hinv route568 (by decide +kernel)

/-- n = 4816289 (mod 8388608): B = 5548365010 (mod 9663676416), clock 30, endpoint 222436079 + 387420489 z. -/
def route569 : Chain :=
  ⟨⟨5548365010, 9663676416⟩, 30, [], 30⟩

theorem line569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5548365010 9663676416 :=
  path (face J) hinv route569 (by decide +kernel)

/-- n = 4816293 (mod 8388608): B = 5548369618 (mod 9663676416), clock 30, endpoint 74145422 + 129140163 z. -/
def route570 : Chain :=
  ⟨⟨5548369618, 9663676416⟩, 30, [], 30⟩

theorem line570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5548369618 9663676416 :=
  path (face J) hinv route570 (by decide +kernel)

/-- n = 4816755 (mod 8388608): B = 5548901842 (mod 9663676416), clock 30, endpoint 222457601 + 387420489 z. -/
def route571 : Chain :=
  ⟨⟨5548901842, 9663676416⟩, 30, [], 30⟩

theorem line571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5548901842 9663676416 :=
  path (face J) hinv route571 (by decide +kernel)

/-- n = 4816869 (mod 8388608): B = 5549033170 (mod 9663676416), clock 30, endpoint 222462866 + 387420489 z. -/
def route572 : Chain :=
  ⟨⟨5549033170, 9663676416⟩, 30, [], 30⟩

theorem line572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5549033170 9663676416 :=
  path (face J) hinv route572 (by decide +kernel)

/-- n = 4816934 (mod 8388608): B = 5549108050 (mod 9663676416), clock 30, endpoint 667397603 + 1162261467 z. -/
def route573 : Chain :=
  ⟨⟨5549108050, 9663676416⟩, 30, [], 30⟩

theorem line573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5549108050 9663676416 :=
  path (face J) hinv route573 (by decide +kernel)

/-- n = 4817135 (mod 8388608): B = 5549339602 (mod 9663676416), clock 30, endpoint 222475151 + 387420489 z. -/
def route574 : Chain :=
  ⟨⟨5549339602, 9663676416⟩, 30, [], 30⟩

theorem line574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5549339602 9663676416 :=
  path (face J) hinv route574 (by decide +kernel)

/-- n = 4817317 (mod 8388608): B = 5549549266 (mod 9663676416), clock 30, endpoint 222483557 + 387420489 z. -/
def route575 : Chain :=
  ⟨⟨5549549266, 9663676416⟩, 30, [], 30⟩

theorem line575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5549549266 9663676416 :=
  path (face J) hinv route575 (by decide +kernel)

/-- n = 4817498 (mod 8388608): B = 5549757778 (mod 9663676416), clock 30, endpoint 2002427237 + 3486784401 z. -/
def route576 : Chain :=
  ⟨⟨5549757778, 9663676416⟩, 30, [], 30⟩

theorem line576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5549757778 9663676416 :=
  path (face J) hinv route576 (by decide +kernel)

/-- n = 4817639 (mod 8388608): B = 5549920210 (mod 9663676416), clock 30, endpoint 24722048 + 43046721 z. -/
def route577 : Chain :=
  ⟨⟨5549920210, 9663676416⟩, 30, [], 30⟩

theorem line577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5549920210 9663676416 :=
  path (face J) hinv route577 (by decide +kernel)

/-- n = 4817656 (mod 8388608): B = 5549939794 (mod 9663676416), clock 30, endpoint 667497638 + 1162261467 z. -/
def route578 : Chain :=
  ⟨⟨5549939794, 9663676416⟩, 30, [], 30⟩

theorem line578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5549939794 9663676416 :=
  path (face J) hinv route578 (by decide +kernel)

/-- n = 4818939 (mod 8388608): B = 5551417810 (mod 9663676416), clock 30, endpoint 74186156 + 129140163 z. -/
def route579 : Chain :=
  ⟨⟨5551417810, 9663676416⟩, 30, [], 30⟩

theorem line579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5551417810 9663676416 :=
  path (face J) hinv route579 (by decide +kernel)

/-- n = 4818994 (mod 8388608): B = 5551481170 (mod 9663676416), clock 30, endpoint 6009147182 + 10460353203 z. -/
def route580 : Chain :=
  ⟨⟨5551481170, 9663676416⟩, 30, [], 30⟩

theorem line580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5551481170 9663676416 :=
  path (face J) hinv route580 (by decide +kernel)

/-- n = 4819015 (mod 8388608): B = 5551505362 (mod 9663676416), clock 30, endpoint 74187326 + 129140163 z. -/
def route581 : Chain :=
  ⟨⟨5551505362, 9663676416⟩, 30, [], 30⟩

theorem line581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5551505362 9663676416 :=
  path (face J) hinv route581 (by decide +kernel)

/-- n = 4819199 (mod 8388608): B = 5551717330 (mod 9663676416), clock 30, endpoint 667711424 + 1162261467 z. -/
def route582 : Chain :=
  ⟨⟨5551717330, 9663676416⟩, 30, [], 30⟩

theorem line582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5551717330 9663676416 :=
  path (face J) hinv route582 (by decide +kernel)

/-- n = 4819319 (mod 8388608): B = 5551855570 (mod 9663676416), clock 30, endpoint 74192006 + 129140163 z. -/
def route583 : Chain :=
  ⟨⟨5551855570, 9663676416⟩, 30, [], 30⟩

theorem line583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5551855570 9663676416 :=
  path (face J) hinv route583 (by decide +kernel)

/-- n = 4820020 (mod 8388608): B = 5552663122 (mod 9663676416), clock 30, endpoint 6010426577 + 10460353203 z. -/
def route584 : Chain :=
  ⟨⟨5552663122, 9663676416⟩, 30, [], 30⟩

theorem line584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5552663122 9663676416 :=
  path (face J) hinv route584 (by decide +kernel)

/-- n = 4820141 (mod 8388608): B = 5552802514 (mod 9663676416), clock 30, endpoint 667841942 + 1162261467 z. -/
def route585 : Chain :=
  ⟨⟨5552802514, 9663676416⟩, 30, [], 30⟩

theorem line585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5552802514 9663676416 :=
  path (face J) hinv route585 (by decide +kernel)

/-- n = 4820715 (mod 8388608): B = 5553463762 (mod 9663676416), clock 30, endpoint 222640490 + 387420489 z. -/
def route586 : Chain :=
  ⟨⟨5553463762, 9663676416⟩, 30, [], 30⟩

theorem line586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5553463762 9663676416 :=
  path (face J) hinv route586 (by decide +kernel)

/-- n = 4820763 (mod 8388608): B = 5553519058 (mod 9663676416), clock 30, endpoint 74214236 + 129140163 z. -/
def route587 : Chain :=
  ⟨⟨5553519058, 9663676416⟩, 30, [], 30⟩

theorem line587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5553519058 9663676416 :=
  path (face J) hinv route587 (by decide +kernel)

/-- n = 4820951 (mod 8388608): B = 5553735634 (mod 9663676416), clock 30, endpoint 2003862503 + 3486784401 z. -/
def route588 : Chain :=
  ⟨⟨5553735634, 9663676416⟩, 30, [], 30⟩

theorem line588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5553735634 9663676416 :=
  path (face J) hinv route588 (by decide +kernel)

/-- n = 4821184 (mod 8388608): B = 5554004050 (mod 9663676416), clock 30, endpoint 2003959349 + 3486784401 z. -/
def route589 : Chain :=
  ⟨⟨5554004050, 9663676416⟩, 30, [], 30⟩

theorem line589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5554004050 9663676416 :=
  path (face J) hinv route589 (by decide +kernel)

/-- n = 4822062 (mod 8388608): B = 5555015506 (mod 9663676416), clock 30, endpoint 668108099 + 1162261467 z. -/
def route590 : Chain :=
  ⟨⟨5555015506, 9663676416⟩, 30, [], 30⟩

theorem line590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5555015506 9663676416 :=
  path (face J) hinv route590 (by decide +kernel)

/-- n = 4822136 (mod 8388608): B = 5555100754 (mod 9663676416), clock 30, endpoint 222706118 + 387420489 z. -/
def route591 : Chain :=
  ⟨⟨5555100754, 9663676416⟩, 30, [], 30⟩

theorem line591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5555100754 9663676416 :=
  path (face J) hinv route591 (by decide +kernel)

/-- n = 4822143 (mod 8388608): B = 5555108818 (mod 9663676416), clock 30, endpoint 222706442 + 387420489 z. -/
def route592 : Chain :=
  ⟨⟨5555108818, 9663676416⟩, 30, [], 30⟩

theorem line592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5555108818 9663676416 :=
  path (face J) hinv route592 (by decide +kernel)

/-- n = 4822228 (mod 8388608): B = 5555206738 (mod 9663676416), clock 30, endpoint 2004393296 + 3486784401 z. -/
def route593 : Chain :=
  ⟨⟨5555206738, 9663676416⟩, 30, [], 30⟩

theorem line593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5555206738 9663676416 :=
  path (face J) hinv route593 (by decide +kernel)

/-- n = 4822632 (mod 8388608): B = 5555672146 (mod 9663676416), clock 30, endpoint 668187074 + 1162261467 z. -/
def route594 : Chain :=
  ⟨⟨5555672146, 9663676416⟩, 30, [], 30⟩

theorem line594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5555672146 9663676416 :=
  path (face J) hinv route594 (by decide +kernel)

/-- n = 4822782 (mod 8388608): B = 5555844946 (mod 9663676416), clock 30, endpoint 222735953 + 387420489 z. -/
def route595 : Chain :=
  ⟨⟨5555844946, 9663676416⟩, 30, [], 30⟩

theorem line595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5555844946 9663676416 :=
  path (face J) hinv route595 (by decide +kernel)

/-- n = 4822866 (mod 8388608): B = 5555941714 (mod 9663676416), clock 30, endpoint 222739832 + 387420489 z. -/
def route596 : Chain :=
  ⟨⟨5555941714, 9663676416⟩, 30, [], 30⟩

theorem line596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5555941714 9663676416 :=
  path (face J) hinv route596 (by decide +kernel)

/-- n = 4823018 (mod 8388608): B = 5556116818 (mod 9663676416), clock 30, endpoint 222746852 + 387420489 z. -/
def route597 : Chain :=
  ⟨⟨5556116818, 9663676416⟩, 30, [], 30⟩

theorem line597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5556116818 9663676416 :=
  path (face J) hinv route597 (by decide +kernel)

/-- n = 4823094 (mod 8388608): B = 5556204370 (mod 9663676416), clock 30, endpoint 222750362 + 387420489 z. -/
def route598 : Chain :=
  ⟨⟨5556204370, 9663676416⟩, 30, [], 30⟩

theorem line598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5556204370 9663676416 :=
  path (face J) hinv route598 (by decide +kernel)

/-- n = 4823258 (mod 8388608): B = 5556393298 (mod 9663676416), clock 30, endpoint 6014464265 + 10460353203 z. -/
def route599 : Chain :=
  ⟨⟨5556393298, 9663676416⟩, 30, [], 30⟩

theorem line599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5556393298 9663676416 :=
  path (face J) hinv route599 (by decide +kernel)

/-- n = 4823385 (mod 8388608): B = 5556539602 (mod 9663676416), clock 30, endpoint 74254601 + 129140163 z. -/
def route600 : Chain :=
  ⟨⟨5556539602, 9663676416⟩, 30, [], 30⟩

theorem line600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5556539602 9663676416 :=
  path (face J) hinv route600 (by decide +kernel)

/-- n = 4823390 (mod 8388608): B = 5556545362 (mod 9663676416), clock 30, endpoint 222764033 + 387420489 z. -/
def route601 : Chain :=
  ⟨⟨5556545362, 9663676416⟩, 30, [], 30⟩

theorem line601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5556545362 9663676416 :=
  path (face J) hinv route601 (by decide +kernel)

/-- n = 4823478 (mod 8388608): B = 5556646738 (mod 9663676416), clock 30, endpoint 668304290 + 1162261467 z. -/
def route602 : Chain :=
  ⟨⟨5556646738, 9663676416⟩, 30, [], 30⟩

theorem line602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5556646738 9663676416 :=
  path (face J) hinv route602 (by decide +kernel)

/-- n = 4823550 (mod 8388608): B = 5556729682 (mod 9663676416), clock 30, endpoint 222771422 + 387420489 z. -/
def route603 : Chain :=
  ⟨⟨5556729682, 9663676416⟩, 30, [], 30⟩

theorem line603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5556729682 9663676416 :=
  path (face J) hinv route603 (by decide +kernel)

/-- n = 4824120 (mod 8388608): B = 5557386322 (mod 9663676416), clock 30, endpoint 222797747 + 387420489 z. -/
def route604 : Chain :=
  ⟨⟨5557386322, 9663676416⟩, 30, [], 30⟩

theorem line604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5557386322 9663676416 :=
  path (face J) hinv route604 (by decide +kernel)

/-- n = 4824158 (mod 8388608): B = 5557430098 (mod 9663676416), clock 30, endpoint 222799502 + 387420489 z. -/
def route605 : Chain :=
  ⟨⟨5557430098, 9663676416⟩, 30, [], 30⟩

theorem line605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5557430098 9663676416 :=
  path (face J) hinv route605 (by decide +kernel)

/-- n = 4824474 (mod 8388608): B = 5557794130 (mod 9663676416), clock 30, endpoint 668442287 + 1162261467 z. -/
def route606 : Chain :=
  ⟨⟨5557794130, 9663676416⟩, 30, [], 30⟩

theorem line606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5557794130 9663676416 :=
  path (face J) hinv route606 (by decide +kernel)

/-- n = 4824683 (mod 8388608): B = 5558034898 (mod 9663676416), clock 30, endpoint 8252732 + 14348907 z. -/
def route607 : Chain :=
  ⟨⟨5558034898, 9663676416⟩, 30, [], 30⟩

theorem line607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5558034898 9663676416 :=
  path (face J) hinv route607 (by decide +kernel)

/-- n = 4825511 (mod 8388608): B = 5558988754 (mod 9663676416), clock 30, endpoint 222861989 + 387420489 z. -/
def route608 : Chain :=
  ⟨⟨5558988754, 9663676416⟩, 30, [], 30⟩

theorem line608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5558988754 9663676416 :=
  path (face J) hinv route608 (by decide +kernel)

/-- n = 4825591 (mod 8388608): B = 5559080914 (mod 9663676416), clock 30, endpoint 668597051 + 1162261467 z. -/
def route609 : Chain :=
  ⟨⟨5559080914, 9663676416⟩, 30, [], 30⟩

theorem line609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5559080914 9663676416 :=
  path (face J) hinv route609 (by decide +kernel)

/-- n = 4825695 (mod 8388608): B = 5559200722 (mod 9663676416), clock 30, endpoint 668611460 + 1162261467 z. -/
def route610 : Chain :=
  ⟨⟨5559200722, 9663676416⟩, 30, [], 30⟩

theorem line610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5559200722 9663676416 :=
  path (face J) hinv route610 (by decide +kernel)

/-- n = 4825967 (mod 8388608): B = 5559514066 (mod 9663676416), clock 30, endpoint 222883049 + 387420489 z. -/
def route611 : Chain :=
  ⟨⟨5559514066, 9663676416⟩, 30, [], 30⟩

theorem line611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5559514066 9663676416 :=
  path (face J) hinv route611 (by decide +kernel)

/-- n = 4825971 (mod 8388608): B = 5559518674 (mod 9663676416), clock 30, endpoint 668649701 + 1162261467 z. -/
def route612 : Chain :=
  ⟨⟨5559518674, 9663676416⟩, 30, [], 30⟩

theorem line612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5559518674 9663676416 :=
  path (face J) hinv route612 (by decide +kernel)

/-- n = 4826342 (mod 8388608): B = 5559946066 (mod 9663676416), clock 30, endpoint 74300123 + 129140163 z. -/
def route613 : Chain :=
  ⟨⟨5559946066, 9663676416⟩, 30, [], 30⟩

theorem line613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5559946066 9663676416 :=
  path (face J) hinv route613 (by decide +kernel)

/-- n = 4827138 (mod 8388608): B = 5560863058 (mod 9663676416), clock 30, endpoint 18057907550 + 31381059609 z. -/
def route614 : Chain :=
  ⟨⟨5560863058, 9663676416⟩, 30, [], 30⟩

theorem line614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5560863058 9663676416 :=
  path (face J) hinv route614 (by decide +kernel)

/-- n = 4827374 (mod 8388608): B = 5561134930 (mod 9663676416), clock 30, endpoint 668844089 + 1162261467 z. -/
def route615 : Chain :=
  ⟨⟨5561134930, 9663676416⟩, 30, [], 30⟩

theorem line615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5561134930 9663676416 :=
  path (face J) hinv route615 (by decide +kernel)

/-- n = 4827390 (mod 8388608): B = 5561153362 (mod 9663676416), clock 30, endpoint 668846306 + 1162261467 z. -/
def route616 : Chain :=
  ⟨⟨5561153362, 9663676416⟩, 30, [], 30⟩

theorem line616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5561153362 9663676416 :=
  path (face J) hinv route616 (by decide +kernel)

/-- n = 4827557 (mod 8388608): B = 5561345746 (mod 9663676416), clock 30, endpoint 668869445 + 1162261467 z. -/
def route617 : Chain :=
  ⟨⟨5561345746, 9663676416⟩, 30, [], 30⟩

theorem line617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5561345746 9663676416 :=
  path (face J) hinv route617 (by decide +kernel)

/-- n = 4827562 (mod 8388608): B = 5561351506 (mod 9663676416), clock 30, endpoint 2006610410 + 3486784401 z. -/
def route618 : Chain :=
  ⟨⟨5561351506, 9663676416⟩, 30, [], 30⟩

theorem line618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5561351506 9663676416 :=
  path (face J) hinv route618 (by decide +kernel)

/-- n = 4827575 (mod 8388608): B = 5561366482 (mod 9663676416), clock 30, endpoint 6019847444 + 10460353203 z. -/
def route619 : Chain :=
  ⟨⟨5561366482, 9663676416⟩, 30, [], 30⟩

theorem line619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5561366482 9663676416 :=
  path (face J) hinv route619 (by decide +kernel)

/-- n = 4827717 (mod 8388608): B = 5561530066 (mod 9663676416), clock 30, endpoint 74321291 + 129140163 z. -/
def route620 : Chain :=
  ⟨⟨5561530066, 9663676416⟩, 30, [], 30⟩

theorem line620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5561530066 9663676416 :=
  path (face J) hinv route620 (by decide +kernel)

/-- n = 4827746 (mod 8388608): B = 5561563474 (mod 9663676416), clock 30, endpoint 2006686892 + 3486784401 z. -/
def route621 : Chain :=
  ⟨⟨5561563474, 9663676416⟩, 30, [], 30⟩

theorem line621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5561563474 9663676416 :=
  path (face J) hinv route621 (by decide +kernel)

/-- n = 4827860 (mod 8388608): B = 5561694802 (mod 9663676416), clock 30, endpoint 2006734277 + 3486784401 z. -/
def route622 : Chain :=
  ⟨⟨5561694802, 9663676416⟩, 30, [], 30⟩

theorem line622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5561694802 9663676416 :=
  path (face J) hinv route622 (by decide +kernel)

/-- n = 4828133 (mod 8388608): B = 5562009298 (mod 9663676416), clock 30, endpoint 222983084 + 387420489 z. -/
def route623 : Chain :=
  ⟨⟨5562009298, 9663676416⟩, 30, [], 30⟩

theorem line623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5562009298 9663676416 :=
  path (face J) hinv route623 (by decide +kernel)

/-- n = 4828344 (mod 8388608): B = 5562252370 (mod 9663676416), clock 30, endpoint 2006935454 + 3486784401 z. -/
def route624 : Chain :=
  ⟨⟨5562252370, 9663676416⟩, 30, [], 30⟩

theorem line624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5562252370 9663676416 :=
  path (face J) hinv route624 (by decide +kernel)

/-- n = 4829425 (mod 8388608): B = 5563497682 (mod 9663676416), clock 30, endpoint 223042754 + 387420489 z. -/
def route625 : Chain :=
  ⟨⟨5563497682, 9663676416⟩, 30, [], 30⟩

theorem line625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5563497682 9663676416 :=
  path (face J) hinv route625 (by decide +kernel)

/-- n = 4830931 (mod 8388608): B = 5565232594 (mod 9663676416), clock 30, endpoint 669336920 + 1162261467 z. -/
def route626 : Chain :=
  ⟨⟨5565232594, 9663676416⟩, 30, [], 30⟩

theorem line626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5565232594 9663676416 :=
  path (face J) hinv route626 (by decide +kernel)

/-- n = 4830953 (mod 8388608): B = 5565257938 (mod 9663676416), clock 30, endpoint 223113323 + 387420489 z. -/
def route627 : Chain :=
  ⟨⟨5565257938, 9663676416⟩, 30, [], 30⟩

theorem line627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5565257938 9663676416 :=
  path (face J) hinv route627 (by decide +kernel)

/-- n = 4831295 (mod 8388608): B = 5565651922 (mod 9663676416), clock 30, endpoint 223129118 + 387420489 z. -/
def route628 : Chain :=
  ⟨⟨5565651922, 9663676416⟩, 30, [], 30⟩

theorem line628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5565651922 9663676416 :=
  path (face J) hinv route628 (by decide +kernel)

/-- n = 4831337 (mod 8388608): B = 5565700306 (mod 9663676416), clock 30, endpoint 669393173 + 1162261467 z. -/
def route629 : Chain :=
  ⟨⟨5565700306, 9663676416⟩, 30, [], 30⟩

theorem line629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5565700306 9663676416 :=
  path (face J) hinv route629 (by decide +kernel)

/-- n = 4831599 (mod 8388608): B = 5566002130 (mod 9663676416), clock 30, endpoint 223143158 + 387420489 z. -/
def route630 : Chain :=
  ⟨⟨5566002130, 9663676416⟩, 30, [], 30⟩

theorem line630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5566002130 9663676416 :=
  path (face J) hinv route630 (by decide +kernel)

/-- n = 4831626 (mod 8388608): B = 5566033234 (mod 9663676416), clock 30, endpoint 669433214 + 1162261467 z. -/
def route631 : Chain :=
  ⟨⟨5566033234, 9663676416⟩, 30, [], 30⟩

theorem line631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5566033234 9663676416 :=
  path (face J) hinv route631 (by decide +kernel)

/-- n = 4831814 (mod 8388608): B = 5566249810 (mod 9663676416), clock 30, endpoint 74384363 + 129140163 z. -/
def route632 : Chain :=
  ⟨⟨5566249810, 9663676416⟩, 30, [], 30⟩

theorem line632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5566249810 9663676416 :=
  path (face J) hinv route632 (by decide +kernel)

/-- n = 4831895 (mod 8388608): B = 5566343122 (mod 9663676416), clock 30, endpoint 223156829 + 387420489 z. -/
def route633 : Chain :=
  ⟨⟨5566343122, 9663676416⟩, 30, [], 30⟩

theorem line633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5566343122 9663676416 :=
  path (face J) hinv route633 (by decide +kernel)

/-- n = 4832207 (mod 8388608): B = 5566702546 (mod 9663676416), clock 30, endpoint 223171238 + 387420489 z. -/
def route634 : Chain :=
  ⟨⟨5566702546, 9663676416⟩, 30, [], 30⟩

theorem line634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5566702546 9663676416 :=
  path (face J) hinv route634 (by decide +kernel)

/-- n = 4832239 (mod 8388608): B = 5566739410 (mod 9663676416), clock 30, endpoint 74390906 + 129140163 z. -/
def route635 : Chain :=
  ⟨⟨5566739410, 9663676416⟩, 30, [], 30⟩

theorem line635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5566739410 9663676416 :=
  path (face J) hinv route635 (by decide +kernel)

/-- n = 4832310 (mod 8388608): B = 5566821202 (mod 9663676416), clock 30, endpoint 669527984 + 1162261467 z. -/
def route636 : Chain :=
  ⟨⟨5566821202, 9663676416⟩, 30, [], 30⟩

theorem line636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5566821202 9663676416 :=
  path (face J) hinv route636 (by decide +kernel)

/-- n = 4832466 (mod 8388608): B = 5567000914 (mod 9663676416), clock 30, endpoint 2008648793 + 3486784401 z. -/
def route637 : Chain :=
  ⟨⟨5567000914, 9663676416⟩, 30, [], 30⟩

theorem line637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5567000914 9663676416 :=
  path (face J) hinv route637 (by decide +kernel)

/-- n = 4832591 (mod 8388608): B = 5567144914 (mod 9663676416), clock 30, endpoint 669566918 + 1162261467 z. -/
def route638 : Chain :=
  ⟨⟨5567144914, 9663676416⟩, 30, [], 30⟩

theorem line638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5567144914 9663676416 :=
  path (face J) hinv route638 (by decide +kernel)

/-- n = 4832614 (mod 8388608): B = 5567171410 (mod 9663676416), clock 30, endpoint 669570104 + 1162261467 z. -/
def route639 : Chain :=
  ⟨⟨5567171410, 9663676416⟩, 30, [], 30⟩

theorem line639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5567171410 9663676416 :=
  path (face J) hinv route639 (by decide +kernel)

/-- n = 4832819 (mod 8388608): B = 5567407570 (mod 9663676416), clock 30, endpoint 669598508 + 1162261467 z. -/
def route640 : Chain :=
  ⟨⟨5567407570, 9663676416⟩, 30, [], 30⟩

theorem line640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5567407570 9663676416 :=
  path (face J) hinv route640 (by decide +kernel)

/-- n = 4833326 (mod 8388608): B = 5567991634 (mod 9663676416), clock 30, endpoint 669668753 + 1162261467 z. -/
def route641 : Chain :=
  ⟨⟨5567991634, 9663676416⟩, 30, [], 30⟩

theorem line641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5567991634 9663676416 :=
  path (face J) hinv route641 (by decide +kernel)

/-- n = 4833446 (mod 8388608): B = 5568129874 (mod 9663676416), clock 30, endpoint 223228460 + 387420489 z. -/
def route642 : Chain :=
  ⟨⟨5568129874, 9663676416⟩, 30, [], 30⟩

theorem line642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5568129874 9663676416 :=
  path (face J) hinv route642 (by decide +kernel)

/-- n = 4833699 (mod 8388608): B = 5568421330 (mod 9663676416), clock 30, endpoint 24804461 + 43046721 z. -/
def route643 : Chain :=
  ⟨⟨5568421330, 9663676416⟩, 30, [], 30⟩

theorem line643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5568421330 9663676416 :=
  path (face J) hinv route643 (by decide +kernel)

/-- n = 4834183 (mod 8388608): B = 5568978898 (mod 9663676416), clock 30, endpoint 223262498 + 387420489 z. -/
def route644 : Chain :=
  ⟨⟨5568978898, 9663676416⟩, 30, [], 30⟩

theorem line644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5568978898 9663676416 :=
  path (face J) hinv route644 (by decide +kernel)

/-- n = 4834259 (mod 8388608): B = 5569066450 (mod 9663676416), clock 30, endpoint 223266008 + 387420489 z. -/
def route645 : Chain :=
  ⟨⟨5569066450, 9663676416⟩, 30, [], 30⟩

theorem line645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5569066450 9663676416 :=
  path (face J) hinv route645 (by decide +kernel)

/-- n = 4835080 (mod 8388608): B = 5570012242 (mod 9663676416), clock 30, endpoint 223303925 + 387420489 z. -/
def route646 : Chain :=
  ⟨⟨5570012242, 9663676416⟩, 30, [], 30⟩

theorem line646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5570012242 9663676416 :=
  path (face J) hinv route646 (by decide +kernel)

/-- n = 4835175 (mod 8388608): B = 5570121682 (mod 9663676416), clock 30, endpoint 669924938 + 1162261467 z. -/
def route647 : Chain :=
  ⟨⟨5570121682, 9663676416⟩, 30, [], 30⟩

theorem line647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5570121682 9663676416 :=
  path (face J) hinv route647 (by decide +kernel)

/-- n = 4835455 (mod 8388608): B = 5570444242 (mod 9663676416), clock 30, endpoint 74440415 + 129140163 z. -/
def route648 : Chain :=
  ⟨⟨5570444242, 9663676416⟩, 30, [], 30⟩

theorem line648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5570444242 9663676416 :=
  path (face J) hinv route648 (by decide +kernel)

/-- n = 4836094 (mod 8388608): B = 5571180370 (mod 9663676416), clock 30, endpoint 2010156797 + 3486784401 z. -/
def route649 : Chain :=
  ⟨⟨5571180370, 9663676416⟩, 30, [], 30⟩

theorem line649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5571180370 9663676416 :=
  path (face J) hinv route649 (by decide +kernel)

/-- n = 4836367 (mod 8388608): B = 5571494866 (mod 9663676416), clock 30, endpoint 74454455 + 129140163 z. -/
def route650 : Chain :=
  ⟨⟨5571494866, 9663676416⟩, 30, [], 30⟩

theorem line650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5571494866 9663676416 :=
  path (face J) hinv route650 (by decide +kernel)

/-- n = 4836631 (mod 8388608): B = 5571798994 (mod 9663676416), clock 30, endpoint 2010380006 + 3486784401 z. -/
def route651 : Chain :=
  ⟨⟨5571798994, 9663676416⟩, 30, [], 30⟩

theorem line651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5571798994 9663676416 :=
  path (face J) hinv route651 (by decide +kernel)

/-- n = 4836998 (mod 8388608): B = 5572221778 (mod 9663676416), clock 30, endpoint 24821390 + 43046721 z. -/
def route652 : Chain :=
  ⟨⟨5572221778, 9663676416⟩, 30, [], 30⟩

theorem line652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5572221778 9663676416 :=
  path (face J) hinv route652 (by decide +kernel)

/-- n = 4837016 (mod 8388608): B = 5572242514 (mod 9663676416), clock 30, endpoint 2010540032 + 3486784401 z. -/
def route653 : Chain :=
  ⟨⟨5572242514, 9663676416⟩, 30, [], 30⟩

theorem line653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5572242514 9663676416 :=
  path (face J) hinv route653 (by decide +kernel)

/-- n = 4837132 (mod 8388608): B = 5572376146 (mod 9663676416), clock 30, endpoint 223398695 + 387420489 z. -/
def route654 : Chain :=
  ⟨⟨5572376146, 9663676416⟩, 30, [], 30⟩

theorem line654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5572376146 9663676416 :=
  path (face J) hinv route654 (by decide +kernel)

/-- n = 4837443 (mod 8388608): B = 5572734418 (mod 9663676416), clock 30, endpoint 670239173 + 1162261467 z. -/
def route655 : Chain :=
  ⟨⟨5572734418, 9663676416⟩, 30, [], 30⟩

theorem line655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5572734418 9663676416 :=
  path (face J) hinv route655 (by decide +kernel)

/-- n = 4837742 (mod 8388608): B = 5573078866 (mod 9663676416), clock 30, endpoint 670280600 + 1162261467 z. -/
def route656 : Chain :=
  ⟨⟨5573078866, 9663676416⟩, 30, [], 30⟩

theorem line656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5573078866 9663676416 :=
  path (face J) hinv route656 (by decide +kernel)

/-- n = 4838039 (mod 8388608): B = 5573421010 (mod 9663676416), clock 30, endpoint 74480195 + 129140163 z. -/
def route657 : Chain :=
  ⟨⟨5573421010, 9663676416⟩, 30, [], 30⟩

theorem line657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5573421010 9663676416 :=
  path (face J) hinv route657 (by decide +kernel)

/-- n = 4838398 (mod 8388608): B = 5573834578 (mod 9663676416), clock 30, endpoint 670371491 + 1162261467 z. -/
def route658 : Chain :=
  ⟨⟨5573834578, 9663676416⟩, 30, [], 30⟩

theorem line658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5573834578 9663676416 :=
  path (face J) hinv route658 (by decide +kernel)

/-- n = 4838626 (mod 8388608): B = 5574097234 (mod 9663676416), clock 30, endpoint 670403081 + 1162261467 z. -/
def route659 : Chain :=
  ⟨⟨5574097234, 9663676416⟩, 30, [], 30⟩

theorem line659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5574097234 9663676416 :=
  path (face J) hinv route659 (by decide +kernel)

/-- n = 4838926 (mod 8388608): B = 5574442834 (mod 9663676416), clock 30, endpoint 223481549 + 387420489 z. -/
def route660 : Chain :=
  ⟨⟨5574442834, 9663676416⟩, 30, [], 30⟩

theorem line660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5574442834 9663676416 :=
  path (face J) hinv route660 (by decide +kernel)

/-- n = 4839306 (mod 8388608): B = 5574880594 (mod 9663676416), clock 30, endpoint 223499099 + 387420489 z. -/
def route661 : Chain :=
  ⟨⟨5574880594, 9663676416⟩, 30, [], 30⟩

theorem line661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5574880594 9663676416 :=
  path (face J) hinv route661 (by decide +kernel)

/-- n = 4839348 (mod 8388608): B = 5574928978 (mod 9663676416), clock 30, endpoint 670503116 + 1162261467 z. -/
def route662 : Chain :=
  ⟨⟨5574928978, 9663676416⟩, 30, [], 30⟩

theorem line662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5574928978 9663676416 :=
  path (face J) hinv route662 (by decide +kernel)

/-- n = 4839382 (mod 8388608): B = 5574968146 (mod 9663676416), clock 30, endpoint 223502609 + 387420489 z. -/
def route663 : Chain :=
  ⟨⟨5574968146, 9663676416⟩, 30, [], 30⟩

theorem line663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5574968146 9663676416 :=
  path (face J) hinv route663 (by decide +kernel)

/-- n = 4839559 (mod 8388608): B = 5575172050 (mod 9663676416), clock 30, endpoint 74503595 + 129140163 z. -/
def route664 : Chain :=
  ⟨⟨5575172050, 9663676416⟩, 30, [], 30⟩

theorem line664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5575172050 9663676416 :=
  path (face J) hinv route664 (by decide +kernel)

/-- n = 4839838 (mod 8388608): B = 5575493458 (mod 9663676416), clock 30, endpoint 223523669 + 387420489 z. -/
def route665 : Chain :=
  ⟨⟨5575493458, 9663676416⟩, 30, [], 30⟩

theorem line665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5575493458 9663676416 :=
  path (face J) hinv route665 (by decide +kernel)

/-- n = 4839982 (mod 8388608): B = 5575659346 (mod 9663676416), clock 30, endpoint 223530320 + 387420489 z. -/
def route666 : Chain :=
  ⟨⟨5575659346, 9663676416⟩, 30, [], 30⟩

theorem line666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5575659346 9663676416 :=
  path (face J) hinv route666 (by decide +kernel)

/-- n = 4839990 (mod 8388608): B = 5575668562 (mod 9663676416), clock 30, endpoint 223530689 + 387420489 z. -/
def route667 : Chain :=
  ⟨⟨5575668562, 9663676416⟩, 30, [], 30⟩

theorem line667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5575668562 9663676416 :=
  path (face J) hinv route667 (by decide +kernel)

/-- n = 4840222 (mod 8388608): B = 5575935826 (mod 9663676416), clock 30, endpoint 670624211 + 1162261467 z. -/
def route668 : Chain :=
  ⟨⟨5575935826, 9663676416⟩, 30, [], 30⟩

theorem line668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5575935826 9663676416 :=
  path (face J) hinv route668 (by decide +kernel)

/-- n = 4840450 (mod 8388608): B = 5576198482 (mod 9663676416), clock 30, endpoint 670655801 + 1162261467 z. -/
def route669 : Chain :=
  ⟨⟨5576198482, 9663676416⟩, 30, [], 30⟩

theorem line669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5576198482 9663676416 :=
  path (face J) hinv route669 (by decide +kernel)

/-- n = 4841337 (mod 8388608): B = 5577220306 (mod 9663676416), clock 30, endpoint 24843656 + 43046721 z. -/
def route670 : Chain :=
  ⟨⟨5577220306, 9663676416⟩, 30, [], 30⟩

theorem line670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5577220306 9663676416 :=
  path (face J) hinv route670 (by decide +kernel)

/-- n = 4841457 (mod 8388608): B = 5577358546 (mod 9663676416), clock 30, endpoint 223598441 + 387420489 z. -/
def route671 : Chain :=
  ⟨⟨5577358546, 9663676416⟩, 30, [], 30⟩

theorem line671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5577358546 9663676416 :=
  path (face J) hinv route671 (by decide +kernel)

/-- n = 4841575 (mod 8388608): B = 5577494482 (mod 9663676416), clock 30, endpoint 670811672 + 1162261467 z. -/
def route672 : Chain :=
  ⟨⟨5577494482, 9663676416⟩, 30, [], 30⟩

theorem line672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5577494482 9663676416 :=
  path (face J) hinv route672 (by decide +kernel)

/-- n = 4841907 (mod 8388608): B = 5577876946 (mod 9663676416), clock 30, endpoint 670857671 + 1162261467 z. -/
def route673 : Chain :=
  ⟨⟨5577876946, 9663676416⟩, 30, [], 30⟩

theorem line673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5577876946 9663676416 :=
  path (face J) hinv route673 (by decide +kernel)

/-- n = 4842690 (mod 8388608): B = 5578778962 (mod 9663676416), clock 30, endpoint 670966157 + 1162261467 z. -/
def route674 : Chain :=
  ⟨⟨5578778962, 9663676416⟩, 30, [], 30⟩

theorem line674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5578778962 9663676416 :=
  path (face J) hinv route674 (by decide +kernel)

/-- n = 4842711 (mod 8388608): B = 5578803154 (mod 9663676416), clock 30, endpoint 223656356 + 387420489 z. -/
def route675 : Chain :=
  ⟨⟨5578803154, 9663676416⟩, 30, [], 30⟩

theorem line675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5578803154 9663676416 :=
  path (face J) hinv route675 (by decide +kernel)

/-- n = 4842902 (mod 8388608): B = 5579023186 (mod 9663676416), clock 30, endpoint 670995530 + 1162261467 z. -/
def route676 : Chain :=
  ⟨⟨5579023186, 9663676416⟩, 30, [], 30⟩

theorem line676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5579023186 9663676416 :=
  path (face J) hinv route676 (by decide +kernel)

/-- n = 4842994 (mod 8388608): B = 5579129170 (mod 9663676416), clock 30, endpoint 671008277 + 1162261467 z. -/
def route677 : Chain :=
  ⟨⟨5579129170, 9663676416⟩, 30, [], 30⟩

theorem line677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5579129170 9663676416 :=
  path (face J) hinv route677 (by decide +kernel)

/-- n = 4843167 (mod 8388608): B = 5579328466 (mod 9663676416), clock 30, endpoint 223677416 + 387420489 z. -/
def route678 : Chain :=
  ⟨⟨5579328466, 9663676416⟩, 30, [], 30⟩

theorem line678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5579328466 9663676416 :=
  path (face J) hinv route678 (by decide +kernel)

/-- n = 4843502 (mod 8388608): B = 5579714386 (mod 9663676416), clock 30, endpoint 2013235985 + 3486784401 z. -/
def route679 : Chain :=
  ⟨⟨5579714386, 9663676416⟩, 30, [], 30⟩

theorem line679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5579714386 9663676416 :=
  path (face J) hinv route679 (by decide +kernel)

/-- n = 4843640 (mod 8388608): B = 5579873362 (mod 9663676416), clock 30, endpoint 671097782 + 1162261467 z. -/
def route680 : Chain :=
  ⟨⟨5579873362, 9663676416⟩, 30, [], 30⟩

theorem line680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5579873362 9663676416 :=
  path (face J) hinv route680 (by decide +kernel)

/-- n = 4843832 (mod 8388608): B = 5580094546 (mod 9663676416), clock 30, endpoint 671124386 + 1162261467 z. -/
def route681 : Chain :=
  ⟨⟨5580094546, 9663676416⟩, 30, [], 30⟩

theorem line681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5580094546 9663676416 :=
  path (face J) hinv route681 (by decide +kernel)

/-- n = 4844034 (mod 8388608): B = 5580327250 (mod 9663676416), clock 30, endpoint 2013457115 + 3486784401 z. -/
def route682 : Chain :=
  ⟨⟨5580327250, 9663676416⟩, 30, [], 30⟩

theorem line682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5580327250 9663676416 :=
  path (face J) hinv route682 (by decide +kernel)

/-- n = 4844654 (mod 8388608): B = 5581041490 (mod 9663676416), clock 30, endpoint 2013714821 + 3486784401 z. -/
def route683 : Chain :=
  ⟨⟨5581041490, 9663676416⟩, 30, [], 30⟩

theorem line683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5581041490 9663676416 :=
  path (face J) hinv route683 (by decide +kernel)

/-- n = 4844746 (mod 8388608): B = 5581147474 (mod 9663676416), clock 30, endpoint 2013753062 + 3486784401 z. -/
def route684 : Chain :=
  ⟨⟨5581147474, 9663676416⟩, 30, [], 30⟩

theorem line684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5581147474 9663676416 :=
  path (face J) hinv route684 (by decide +kernel)

/-- n = 4844757 (mod 8388608): B = 5581160146 (mod 9663676416), clock 30, endpoint 24861206 + 43046721 z. -/
def route685 : Chain :=
  ⟨⟨5581160146, 9663676416⟩, 30, [], 30⟩

theorem line685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5581160146 9663676416 :=
  path (face J) hinv route685 (by decide +kernel)

/-- n = 4845018 (mod 8388608): B = 5581460818 (mod 9663676416), clock 30, endpoint 2013866120 + 3486784401 z. -/
def route686 : Chain :=
  ⟨⟨5581460818, 9663676416⟩, 30, [], 30⟩

theorem line686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5581460818 9663676416 :=
  path (face J) hinv route686 (by decide +kernel)

/-- n = 4845027 (mod 8388608): B = 5581471186 (mod 9663676416), clock 30, endpoint 24862592 + 43046721 z. -/
def route687 : Chain :=
  ⟨⟨5581471186, 9663676416⟩, 30, [], 30⟩

theorem line687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5581471186 9663676416 :=
  path (face J) hinv route687 (by decide +kernel)

/-- n = 4845208 (mod 8388608): B = 5581679698 (mod 9663676416), clock 30, endpoint 2013945095 + 3486784401 z. -/
def route688 : Chain :=
  ⟨⟨5581679698, 9663676416⟩, 30, [], 30⟩

theorem line688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5581679698 9663676416 :=
  path (face J) hinv route688 (by decide +kernel)

/-- n = 4845606 (mod 8388608): B = 5582138194 (mod 9663676416), clock 30, endpoint 223790060 + 387420489 z. -/
def route689 : Chain :=
  ⟨⟨5582138194, 9663676416⟩, 30, [], 30⟩

theorem line689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5582138194 9663676416 :=
  path (face J) hinv route689 (by decide +kernel)

/-- n = 4846599 (mod 8388608): B = 5583282130 (mod 9663676416), clock 30, endpoint 671507759 + 1162261467 z. -/
def route690 : Chain :=
  ⟨⟨5583282130, 9663676416⟩, 30, [], 30⟩

theorem line690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5583282130 9663676416 :=
  path (face J) hinv route690 (by decide +kernel)

/-- n = 4846785 (mod 8388608): B = 5583496402 (mod 9663676416), clock 30, endpoint 223844510 + 387420489 z. -/
def route691 : Chain :=
  ⟨⟨5583496402, 9663676416⟩, 30, [], 30⟩

theorem line691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5583496402 9663676416 :=
  path (face J) hinv route691 (by decide +kernel)

/-- n = 4847043 (mod 8388608): B = 5583793618 (mod 9663676416), clock 30, endpoint 223856426 + 387420489 z. -/
def route692 : Chain :=
  ⟨⟨5583793618, 9663676416⟩, 30, [], 30⟩

theorem line692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5583793618 9663676416 :=
  path (face J) hinv route692 (by decide +kernel)

/-- n = 4847306 (mod 8388608): B = 5584096594 (mod 9663676416), clock 30, endpoint 671605715 + 1162261467 z. -/
def route693 : Chain :=
  ⟨⟨5584096594, 9663676416⟩, 30, [], 30⟩

theorem line693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5584096594 9663676416 :=
  path (face J) hinv route693 (by decide +kernel)

/-- n = 4847838 (mod 8388608): B = 5584709458 (mod 9663676416), clock 30, endpoint 671679425 + 1162261467 z. -/
def route694 : Chain :=
  ⟨⟨5584709458, 9663676416⟩, 30, [], 30⟩

theorem line694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5584709458 9663676416 :=
  path (face J) hinv route694 (by decide +kernel)

/-- n = 4847967 (mod 8388608): B = 5584858066 (mod 9663676416), clock 30, endpoint 671697299 + 1162261467 z. -/
def route695 : Chain :=
  ⟨⟨5584858066, 9663676416⟩, 30, [], 30⟩

theorem line695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5584858066 9663676416 :=
  path (face J) hinv route695 (by decide +kernel)

/-- n = 4848598 (mod 8388608): B = 5585584978 (mod 9663676416), clock 30, endpoint 671784725 + 1162261467 z. -/
def route696 : Chain :=
  ⟨⟨5585584978, 9663676416⟩, 30, [], 30⟩

theorem line696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5585584978 9663676416 :=
  path (face J) hinv route696 (by decide +kernel)

/-- n = 4848786 (mod 8388608): B = 5585801554 (mod 9663676416), clock 30, endpoint 74645642 + 129140163 z. -/
def route697 : Chain :=
  ⟨⟨5585801554, 9663676416⟩, 30, [], 30⟩

theorem line697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5585801554 9663676416 :=
  path (face J) hinv route697 (by decide +kernel)

/-- n = 4848867 (mod 8388608): B = 5585894866 (mod 9663676416), clock 30, endpoint 223940666 + 387420489 z. -/
def route698 : Chain :=
  ⟨⟨5585894866, 9663676416⟩, 30, [], 30⟩

theorem line698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5585894866 9663676416 :=
  path (face J) hinv route698 (by decide +kernel)

/-- n = 4849082 (mod 8388608): B = 5586142546 (mod 9663676416), clock 30, endpoint 671851784 + 1162261467 z. -/
def route699 : Chain :=
  ⟨⟨5586142546, 9663676416⟩, 30, [], 30⟩

theorem line699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5586142546 9663676416 :=
  path (face J) hinv route699 (by decide +kernel)

/-- n = 4849626 (mod 8388608): B = 5586769234 (mod 9663676416), clock 30, endpoint 6047344403 + 10460353203 z. -/
def route700 : Chain :=
  ⟨⟨5586769234, 9663676416⟩, 30, [], 30⟩

theorem line700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5586769234 9663676416 :=
  path (face J) hinv route700 (by decide +kernel)

/-- n = 4849707 (mod 8388608): B = 5586862546 (mod 9663676416), clock 30, endpoint 671938379 + 1162261467 z. -/
def route701 : Chain :=
  ⟨⟨5586862546, 9663676416⟩, 30, [], 30⟩

theorem line701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5586862546 9663676416 :=
  path (face J) hinv route701 (by decide +kernel)

/-- n = 4849867 (mod 8388608): B = 5587046866 (mod 9663676416), clock 30, endpoint 671960549 + 1162261467 z. -/
def route702 : Chain :=
  ⟨⟨5587046866, 9663676416⟩, 30, [], 30⟩

theorem line702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5587046866 9663676416 :=
  path (face J) hinv route702 (by decide +kernel)

/-- n = 4850007 (mod 8388608): B = 5587208146 (mod 9663676416), clock 30, endpoint 223993316 + 387420489 z. -/
def route703 : Chain :=
  ⟨⟨5587208146, 9663676416⟩, 30, [], 30⟩

theorem line703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5587208146 9663676416 :=
  path (face J) hinv route703 (by decide +kernel)

/-- n = 4851103 (mod 8388608): B = 5588470738 (mod 9663676416), clock 30, endpoint 672131798 + 1162261467 z. -/
def route704 : Chain :=
  ⟨⟨5588470738, 9663676416⟩, 30, [], 30⟩

theorem line704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5588470738 9663676416 :=
  path (face J) hinv route704 (by decide +kernel)

/-- n = 4851135 (mod 8388608): B = 5588507602 (mod 9663676416), clock 30, endpoint 74681804 + 129140163 z. -/
def route705 : Chain :=
  ⟨⟨5588507602, 9663676416⟩, 30, [], 30⟩

theorem line705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5588507602 9663676416 :=
  path (face J) hinv route705 (by decide +kernel)

/-- n = 4851635 (mod 8388608): B = 5589083602 (mod 9663676416), clock 30, endpoint 672205508 + 1162261467 z. -/
def route706 : Chain :=
  ⟨⟨5589083602, 9663676416⟩, 30, [], 30⟩

theorem line706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5589083602 9663676416 :=
  path (face J) hinv route706 (by decide +kernel)

/-- n = 4851733 (mod 8388608): B = 5589196498 (mod 9663676416), clock 30, endpoint 74691011 + 129140163 z. -/
def route707 : Chain :=
  ⟨⟨5589196498, 9663676416⟩, 30, [], 30⟩

theorem line707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5589196498 9663676416 :=
  path (face J) hinv route707 (by decide +kernel)

/-- n = 4852159 (mod 8388608): B = 5589687250 (mod 9663676416), clock 30, endpoint 2016834329 + 3486784401 z. -/
def route708 : Chain :=
  ⟨⟨5589687250, 9663676416⟩, 30, [], 30⟩

theorem line708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5589687250 9663676416 :=
  path (face J) hinv route708 (by decide +kernel)

/-- n = 4852254 (mod 8388608): B = 5589796690 (mod 9663676416), clock 30, endpoint 6050621450 + 10460353203 z. -/
def route709 : Chain :=
  ⟨⟨5589796690, 9663676416⟩, 30, [], 30⟩

theorem line709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5589796690 9663676416 :=
  path (face J) hinv route709 (by decide +kernel)

/-- n = 4852313 (mod 8388608): B = 5589864658 (mod 9663676416), clock 30, endpoint 74699939 + 129140163 z. -/
def route710 : Chain :=
  ⟨⟨5589864658, 9663676416⟩, 30, [], 30⟩

theorem line710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5589864658 9663676416 :=
  path (face J) hinv route710 (by decide +kernel)

/-- n = 4852325 (mod 8388608): B = 5589878482 (mod 9663676416), clock 30, endpoint 224100371 + 387420489 z. -/
def route711 : Chain :=
  ⟨⟨5589878482, 9663676416⟩, 30, [], 30⟩

theorem line711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5589878482 9663676416 :=
  path (face J) hinv route711 (by decide +kernel)

/-- n = 4852655 (mod 8388608): B = 5590258642 (mod 9663676416), clock 30, endpoint 74705204 + 129140163 z. -/
def route712 : Chain :=
  ⟨⟨5590258642, 9663676416⟩, 30, [], 30⟩

theorem line712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5590258642 9663676416 :=
  path (face J) hinv route712 (by decide +kernel)

/-- n = 4853346 (mod 8388608): B = 5591054674 (mod 9663676416), clock 30, endpoint 672442571 + 1162261467 z. -/
def route713 : Chain :=
  ⟨⟨5591054674, 9663676416⟩, 30, [], 30⟩

theorem line713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5591054674 9663676416 :=
  path (face J) hinv route713 (by decide +kernel)

/-- n = 4853594 (mod 8388608): B = 5591340370 (mod 9663676416), clock 30, endpoint 2017430795 + 3486784401 z. -/
def route714 : Chain :=
  ⟨⟨5591340370, 9663676416⟩, 30, [], 30⟩

theorem line714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5591340370 9663676416 :=
  path (face J) hinv route714 (by decide +kernel)

/-- n = 4853762 (mod 8388608): B = 5591533906 (mod 9663676416), clock 30, endpoint 224166737 + 387420489 z. -/
def route715 : Chain :=
  ⟨⟨5591533906, 9663676416⟩, 30, [], 30⟩

theorem line715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5591533906 9663676416 :=
  path (face J) hinv route715 (by decide +kernel)

/-- n = 4853907 (mod 8388608): B = 5591700946 (mod 9663676416), clock 30, endpoint 2017560899 + 3486784401 z. -/
def route716 : Chain :=
  ⟨⟨5591700946, 9663676416⟩, 30, [], 30⟩

theorem line716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5591700946 9663676416 :=
  path (face J) hinv route716 (by decide +kernel)

/-- n = 4854023 (mod 8388608): B = 5591834578 (mod 9663676416), clock 30, endpoint 74726264 + 129140163 z. -/
def route717 : Chain :=
  ⟨⟨5591834578, 9663676416⟩, 30, [], 30⟩

theorem line717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5591834578 9663676416 :=
  path (face J) hinv route717 (by decide +kernel)

/-- n = 4854280 (mod 8388608): B = 5592130642 (mod 9663676416), clock 30, endpoint 672571979 + 1162261467 z. -/
def route718 : Chain :=
  ⟨⟨5592130642, 9663676416⟩, 30, [], 30⟩

theorem line718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5592130642 9663676416 :=
  path (face J) hinv route718 (by decide +kernel)

/-- n = 4854469 (mod 8388608): B = 5592348370 (mod 9663676416), clock 30, endpoint 74733131 + 129140163 z. -/
def route719 : Chain :=
  ⟨⟨5592348370, 9663676416⟩, 30, [], 30⟩

theorem line719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5592348370 9663676416 :=
  path (face J) hinv route719 (by decide +kernel)

/-- n = 4855122 (mod 8388608): B = 5593100626 (mod 9663676416), clock 30, endpoint 672688640 + 1162261467 z. -/
def route720 : Chain :=
  ⟨⟨5593100626, 9663676416⟩, 30, [], 30⟩

theorem line720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5593100626 9663676416 :=
  path (face J) hinv route720 (by decide +kernel)

/-- n = 4855139 (mod 8388608): B = 5593120210 (mod 9663676416), clock 30, endpoint 74743445 + 129140163 z. -/
def route721 : Chain :=
  ⟨⟨5593120210, 9663676416⟩, 30, [], 30⟩

theorem line721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5593120210 9663676416 :=
  path (face J) hinv route721 (by decide +kernel)

/-- n = 4855175 (mod 8388608): B = 5593161682 (mod 9663676416), clock 30, endpoint 224231996 + 387420489 z. -/
def route722 : Chain :=
  ⟨⟨5593161682, 9663676416⟩, 30, [], 30⟩

theorem line722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5593161682 9663676416 :=
  path (face J) hinv route722 (by decide +kernel)

/-- n = 4855459 (mod 8388608): B = 5593488850 (mod 9663676416), clock 30, endpoint 24916124 + 43046721 z. -/
def route723 : Chain :=
  ⟨⟨5593488850, 9663676416⟩, 30, [], 30⟩

theorem line723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5593488850 9663676416 :=
  path (face J) hinv route723 (by decide +kernel)

/-- n = 4858583 (mod 8388608): B = 5597087698 (mod 9663676416), clock 30, endpoint 74796464 + 129140163 z. -/
def route724 : Chain :=
  ⟨⟨5597087698, 9663676416⟩, 30, [], 30⟩

theorem line724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5597087698 9663676416 :=
  path (face J) hinv route724 (by decide +kernel)

/-- n = 4858772 (mod 8388608): B = 5597305426 (mod 9663676416), clock 30, endpoint 673194356 + 1162261467 z. -/
def route725 : Chain :=
  ⟨⟨5597305426, 9663676416⟩, 30, [], 30⟩

theorem line725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5597305426 9663676416 :=
  path (face J) hinv route725 (by decide +kernel)

/-- n = 4858826 (mod 8388608): B = 5597367634 (mod 9663676416), clock 30, endpoint 673201838 + 1162261467 z. -/
def route726 : Chain :=
  ⟨⟨5597367634, 9663676416⟩, 30, [], 30⟩

theorem line726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5597367634 9663676416 :=
  path (face J) hinv route726 (by decide +kernel)

/-- n = 4859790 (mod 8388608): B = 5598478162 (mod 9663676416), clock 30, endpoint 2020006208 + 3486784401 z. -/
def route727 : Chain :=
  ⟨⟨5598478162, 9663676416⟩, 30, [], 30⟩

theorem line727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5598478162 9663676416 :=
  path (face J) hinv route727 (by decide +kernel)

/-- n = 4860027 (mod 8388608): B = 5598751186 (mod 9663676416), clock 30, endpoint 74818694 + 129140163 z. -/
def route728 : Chain :=
  ⟨⟨5598751186, 9663676416⟩, 30, [], 30⟩

theorem line728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5598751186 9663676416 :=
  path (face J) hinv route728 (by decide +kernel)

/-- n = 4860347 (mod 8388608): B = 5599119826 (mod 9663676416), clock 30, endpoint 24941207 + 43046721 z. -/
def route729 : Chain :=
  ⟨⟨5599119826, 9663676416⟩, 30, [], 30⟩

theorem line729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5599119826 9663676416 :=
  path (face J) hinv route729 (by decide +kernel)

/-- n = 4860526 (mod 8388608): B = 5599326034 (mod 9663676416), clock 30, endpoint 224479127 + 387420489 z. -/
def route730 : Chain :=
  ⟨⟨5599326034, 9663676416⟩, 30, [], 30⟩

theorem line730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5599326034 9663676416 :=
  path (face J) hinv route730 (by decide +kernel)

/-- n = 4860564 (mod 8388608): B = 5599369810 (mod 9663676416), clock 30, endpoint 673442642 + 1162261467 z. -/
def route731 : Chain :=
  ⟨⟨5599369810, 9663676416⟩, 30, [], 30⟩

theorem line731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5599369810 9663676416 :=
  path (face J) hinv route731 (by decide +kernel)

/-- n = 4860742 (mod 8388608): B = 5599574866 (mod 9663676416), clock 30, endpoint 74829701 + 129140163 z. -/
def route732 : Chain :=
  ⟨⟨5599574866, 9663676416⟩, 30, [], 30⟩

theorem line732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5599574866 9663676416 :=
  path (face J) hinv route732 (by decide +kernel)

/-- n = 4862003 (mod 8388608): B = 5601027538 (mod 9663676416), clock 30, endpoint 673642019 + 1162261467 z. -/
def route733 : Chain :=
  ⟨⟨5601027538, 9663676416⟩, 30, [], 30⟩

theorem line733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5601027538 9663676416 :=
  path (face J) hinv route733 (by decide +kernel)

/-- n = 4862123 (mod 8388608): B = 5601165778 (mod 9663676416), clock 30, endpoint 224552882 + 387420489 z. -/
def route734 : Chain :=
  ⟨⟨5601165778, 9663676416⟩, 30, [], 30⟩

theorem line734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5601165778 9663676416 :=
  path (face J) hinv route734 (by decide +kernel)

/-- n = 4862191 (mod 8388608): B = 5601244114 (mod 9663676416), clock 30, endpoint 224556023 + 387420489 z. -/
def route735 : Chain :=
  ⟨⟨5601244114, 9663676416⟩, 30, [], 30⟩

theorem line735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5601244114 9663676416 :=
  path (face J) hinv route735 (by decide +kernel)

/-- n = 4862627 (mod 8388608): B = 5601746386 (mod 9663676416), clock 30, endpoint 24952907 + 43046721 z. -/
def route736 : Chain :=
  ⟨⟨5601746386, 9663676416⟩, 30, [], 30⟩

theorem line736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5601746386 9663676416 :=
  path (face J) hinv route736 (by decide +kernel)

/-- n = 4863027 (mod 8388608): B = 5602207186 (mod 9663676416), clock 30, endpoint 224594633 + 387420489 z. -/
def route737 : Chain :=
  ⟨⟨5602207186, 9663676416⟩, 30, [], 30⟩

theorem line737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5602207186 9663676416 :=
  path (face J) hinv route737 (by decide +kernel)

/-- n = 4863103 (mod 8388608): B = 5602294738 (mod 9663676416), clock 30, endpoint 224598143 + 387420489 z. -/
def route738 : Chain :=
  ⟨⟨5602294738, 9663676416⟩, 30, [], 30⟩

theorem line738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5602294738 9663676416 :=
  path (face J) hinv route738 (by decide +kernel)

/-- n = 4863480 (mod 8388608): B = 5602729042 (mod 9663676416), clock 30, endpoint 673846661 + 1162261467 z. -/
def route739 : Chain :=
  ⟨⟨5602729042, 9663676416⟩, 30, [], 30⟩

theorem line739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5602729042 9663676416 :=
  path (face J) hinv route739 (by decide +kernel)

/-- n = 4863518 (mod 8388608): B = 5602772818 (mod 9663676416), clock 30, endpoint 673851926 + 1162261467 z. -/
def route740 : Chain :=
  ⟨⟨5602772818, 9663676416⟩, 30, [], 30⟩

theorem line740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5602772818 9663676416 :=
  path (face J) hinv route740 (by decide +kernel)

/-- n = 4863746 (mod 8388608): B = 5603035474 (mod 9663676416), clock 30, endpoint 673883516 + 1162261467 z. -/
def route741 : Chain :=
  ⟨⟨5603035474, 9663676416⟩, 30, [], 30⟩

theorem line741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5603035474 9663676416 :=
  path (face J) hinv route741 (by decide +kernel)

/-- n = 4863789 (mod 8388608): B = 5603085010 (mod 9663676416), clock 30, endpoint 74876609 + 129140163 z. -/
def route742 : Chain :=
  ⟨⟨5603085010, 9663676416⟩, 30, [], 30⟩

theorem line742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5603085010 9663676416 :=
  path (face J) hinv route742 (by decide +kernel)

/-- n = 4864015 (mod 8388608): B = 5603345362 (mod 9663676416), clock 30, endpoint 224640263 + 387420489 z. -/
def route743 : Chain :=
  ⟨⟨5603345362, 9663676416⟩, 30, [], 30⟩

theorem line743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5603345362 9663676416 :=
  path (face J) hinv route743 (by decide +kernel)

/-- n = 4864413 (mod 8388608): B = 5603803858 (mod 9663676416), clock 30, endpoint 8320691 + 14348907 z. -/
def route744 : Chain :=
  ⟨⟨5603803858, 9663676416⟩, 30, [], 30⟩

theorem line744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5603803858 9663676416 :=
  path (face J) hinv route744 (by decide +kernel)

/-- n = 4864768 (mod 8388608): B = 5604212818 (mod 9663676416), clock 30, endpoint 224675039 + 387420489 z. -/
def route745 : Chain :=
  ⟨⟨5604212818, 9663676416⟩, 30, [], 30⟩

theorem line745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5604212818 9663676416 :=
  path (face J) hinv route745 (by decide +kernel)

/-- n = 4864815 (mod 8388608): B = 5604266962 (mod 9663676416), clock 30, endpoint 74892404 + 129140163 z. -/
def route746 : Chain :=
  ⟨⟨5604266962, 9663676416⟩, 30, [], 30⟩

theorem line746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5604266962 9663676416 :=
  path (face J) hinv route746 (by decide +kernel)

/-- n = 4864920 (mod 8388608): B = 5604387922 (mod 9663676416), clock 30, endpoint 224682059 + 387420489 z. -/
def route747 : Chain :=
  ⟨⟨5604387922, 9663676416⟩, 30, [], 30⟩

theorem line747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5604387922 9663676416 :=
  path (face J) hinv route747 (by decide +kernel)

/-- n = 4865271 (mod 8388608): B = 5604792274 (mod 9663676416), clock 30, endpoint 74899424 + 129140163 z. -/
def route748 : Chain :=
  ⟨⟨5604792274, 9663676416⟩, 30, [], 30⟩

theorem line748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5604792274 9663676416 :=
  path (face J) hinv route748 (by decide +kernel)

/-- n = 4865523 (mod 8388608): B = 5605082578 (mod 9663676416), clock 30, endpoint 74903303 + 129140163 z. -/
def route749 : Chain :=
  ⟨⟨5605082578, 9663676416⟩, 30, [], 30⟩

theorem line749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5605082578 9663676416 :=
  path (face J) hinv route749 (by decide +kernel)

/-- n = 4865547 (mod 8388608): B = 5605110226 (mod 9663676416), clock 30, endpoint 674133050 + 1162261467 z. -/
def route750 : Chain :=
  ⟨⟨5605110226, 9663676416⟩, 30, [], 30⟩

theorem line750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5605110226 9663676416 :=
  path (face J) hinv route750 (by decide +kernel)

/-- n = 4865839 (mod 8388608): B = 5605446610 (mod 9663676416), clock 30, endpoint 224724503 + 387420489 z. -/
def route751 : Chain :=
  ⟨⟨5605446610, 9663676416⟩, 30, [], 30⟩

theorem line751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5605446610 9663676416 :=
  path (face J) hinv route751 (by decide +kernel)

/-- n = 4865877 (mod 8388608): B = 5605490386 (mod 9663676416), clock 30, endpoint 224726258 + 387420489 z. -/
def route752 : Chain :=
  ⟨⟨5605490386, 9663676416⟩, 30, [], 30⟩

theorem line752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5605490386 9663676416 :=
  path (face J) hinv route752 (by decide +kernel)

/-- n = 4866283 (mod 8388608): B = 5605958098 (mod 9663676416), clock 30, endpoint 74915003 + 129140163 z. -/
def route753 : Chain :=
  ⟨⟨5605958098, 9663676416⟩, 30, [], 30⟩

theorem line753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5605958098 9663676416 :=
  path (face J) hinv route753 (by decide +kernel)

/-- n = 4866287 (mod 8388608): B = 5605962706 (mod 9663676416), clock 30, endpoint 674235578 + 1162261467 z. -/
def route754 : Chain :=
  ⟨⟨5605962706, 9663676416⟩, 30, [], 30⟩

theorem line754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5605962706 9663676416 :=
  path (face J) hinv route754 (by decide +kernel)

/-- n = 4866295 (mod 8388608): B = 5605971922 (mod 9663676416), clock 30, endpoint 224745563 + 387420489 z. -/
def route755 : Chain :=
  ⟨⟨5605971922, 9663676416⟩, 30, [], 30⟩

theorem line755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5605971922 9663676416 :=
  path (face J) hinv route755 (by decide +kernel)

/-- n = 4866383 (mod 8388608): B = 5606073298 (mod 9663676416), clock 30, endpoint 674248880 + 1162261467 z. -/
def route756 : Chain :=
  ⟨⟨5606073298, 9663676416⟩, 30, [], 30⟩

theorem line756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5606073298 9663676416 :=
  path (face J) hinv route756 (by decide +kernel)

/-- n = 4867124 (mod 8388608): B = 5606926930 (mod 9663676416), clock 30, endpoint 224783849 + 387420489 z. -/
def route757 : Chain :=
  ⟨⟨5606926930, 9663676416⟩, 30, [], 30⟩

theorem line757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5606926930 9663676416 :=
  path (face J) hinv route757 (by decide +kernel)

/-- n = 4867651 (mod 8388608): B = 5607534034 (mod 9663676416), clock 30, endpoint 74936063 + 129140163 z. -/
def route758 : Chain :=
  ⟨⟨5607534034, 9663676416⟩, 30, [], 30⟩

theorem line758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5607534034 9663676416 :=
  path (face J) hinv route758 (by decide +kernel)

/-- n = 4867929 (mod 8388608): B = 5607854290 (mod 9663676416), clock 30, endpoint 224821028 + 387420489 z. -/
def route759 : Chain :=
  ⟨⟨5607854290, 9663676416⟩, 30, [], 30⟩

theorem line759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5607854290 9663676416 :=
  path (face J) hinv route759 (by decide +kernel)

/-- n = 4868447 (mod 8388608): B = 5608451026 (mod 9663676416), clock 30, endpoint 2023604552 + 3486784401 z. -/
def route760 : Chain :=
  ⟨⟨5608451026, 9663676416⟩, 30, [], 30⟩

theorem line760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5608451026 9663676416 :=
  path (face J) hinv route760 (by decide +kernel)

/-- n = 4868487 (mod 8388608): B = 5608497106 (mod 9663676416), clock 30, endpoint 74948933 + 129140163 z. -/
def route761 : Chain :=
  ⟨⟨5608497106, 9663676416⟩, 30, [], 30⟩

theorem line761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5608497106 9663676416 :=
  path (face J) hinv route761 (by decide +kernel)

/-- n = 4868591 (mod 8388608): B = 5608616914 (mod 9663676416), clock 30, endpoint 74950535 + 129140163 z. -/
def route762 : Chain :=
  ⟨⟨5608616914, 9663676416⟩, 30, [], 30⟩

theorem line762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5608616914 9663676416 :=
  path (face J) hinv route762 (by decide +kernel)

/-- n = 4868783 (mod 8388608): B = 5608838098 (mod 9663676416), clock 30, endpoint 24984497 + 43046721 z. -/
def route763 : Chain :=
  ⟨⟨5608838098, 9663676416⟩, 30, [], 30⟩

theorem line763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5608838098 9663676416 :=
  path (face J) hinv route763 (by decide +kernel)

/-- n = 4869285 (mod 8388608): B = 5609416402 (mod 9663676416), clock 30, endpoint 74961218 + 129140163 z. -/
def route764 : Chain :=
  ⟨⟨5609416402, 9663676416⟩, 30, [], 30⟩

theorem line764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5609416402 9663676416 :=
  path (face J) hinv route764 (by decide +kernel)

/-- n = 4869618 (mod 8388608): B = 5609800018 (mod 9663676416), clock 30, endpoint 674697095 + 1162261467 z. -/
def route765 : Chain :=
  ⟨⟨5609800018, 9663676416⟩, 30, [], 30⟩

theorem line765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5609800018 9663676416 :=
  path (face J) hinv route765 (by decide +kernel)

/-- n = 4869960 (mod 8388608): B = 5610194002 (mod 9663676416), clock 30, endpoint 674744480 + 1162261467 z. -/
def route766 : Chain :=
  ⟨⟨5610194002, 9663676416⟩, 30, [], 30⟩

theorem line766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5610194002 9663676416 :=
  path (face J) hinv route766 (by decide +kernel)

/-- n = 4870164 (mod 8388608): B = 5610429010 (mod 9663676416), clock 30, endpoint 224924249 + 387420489 z. -/
def route767 : Chain :=
  ⟨⟨5610429010, 9663676416⟩, 30, [], 30⟩

theorem line767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5610429010 9663676416 :=
  path (face J) hinv route767 (by decide +kernel)

/-- n = 4870590 (mod 8388608): B = 5610919762 (mod 9663676416), clock 30, endpoint 224943923 + 387420489 z. -/
def route768 : Chain :=
  ⟨⟨5610919762, 9663676416⟩, 30, [], 30⟩

theorem line768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5610919762 9663676416 :=
  path (face J) hinv route768 (by decide +kernel)

/-- n = 4870780 (mod 8388608): B = 5611138642 (mod 9663676416), clock 30, endpoint 224952698 + 387420489 z. -/
def route769 : Chain :=
  ⟨⟨5611138642, 9663676416⟩, 30, [], 30⟩

theorem line769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5611138642 9663676416 :=
  path (face J) hinv route769 (by decide +kernel)

/-- n = 4870840 (mod 8388608): B = 5611207762 (mod 9663676416), clock 30, endpoint 674866406 + 1162261467 z. -/
def route770 : Chain :=
  ⟨⟨5611207762, 9663676416⟩, 30, [], 30⟩

theorem line770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5611207762 9663676416 :=
  path (face J) hinv route770 (by decide +kernel)

/-- n = 4870995 (mod 8388608): B = 5611386322 (mod 9663676416), clock 30, endpoint 74987543 + 129140163 z. -/
def route771 : Chain :=
  ⟨⟨5611386322, 9663676416⟩, 30, [], 30⟩

theorem line771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5611386322 9663676416 :=
  path (face J) hinv route771 (by decide +kernel)

/-- n = 4871086 (mod 8388608): B = 5611491154 (mod 9663676416), clock 30, endpoint 2024701469 + 3486784401 z. -/
def route772 : Chain :=
  ⟨⟨5611491154, 9663676416⟩, 30, [], 30⟩

theorem line772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5611491154 9663676416 :=
  path (face J) hinv route772 (by decide +kernel)

/-- n = 4871202 (mod 8388608): B = 5611624786 (mod 9663676416), clock 30, endpoint 674916563 + 1162261467 z. -/
def route773 : Chain :=
  ⟨⟨5611624786, 9663676416⟩, 30, [], 30⟩

theorem line773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5611624786 9663676416 :=
  path (face J) hinv route773 (by decide +kernel)

/-- n = 4871272 (mod 8388608): B = 5611705426 (mod 9663676416), clock 30, endpoint 2024778782 + 3486784401 z. -/
def route774 : Chain :=
  ⟨⟨5611705426, 9663676416⟩, 30, [], 30⟩

theorem line774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5611705426 9663676416 :=
  path (face J) hinv route774 (by decide +kernel)

/-- n = 4871614 (mod 8388608): B = 5612099410 (mod 9663676416), clock 30, endpoint 2024920937 + 3486784401 z. -/
def route775 : Chain :=
  ⟨⟨5612099410, 9663676416⟩, 30, [], 30⟩

theorem line775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5612099410 9663676416 :=
  path (face J) hinv route775 (by decide +kernel)

/-- n = 4871666 (mod 8388608): B = 5612159314 (mod 9663676416), clock 30, endpoint 6074827652 + 10460353203 z. -/
def route776 : Chain :=
  ⟨⟨5612159314, 9663676416⟩, 30, [], 30⟩

theorem line776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5612159314 9663676416 :=
  path (face J) hinv route776 (by decide +kernel)

/-- n = 4872019 (mod 8388608): B = 5612565970 (mod 9663676416), clock 30, endpoint 2025089282 + 3486784401 z. -/
def route777 : Chain :=
  ⟨⟨5612565970, 9663676416⟩, 30, [], 30⟩

theorem line777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5612565970 9663676416 :=
  path (face J) hinv route777 (by decide +kernel)

/-- n = 4872190 (mod 8388608): B = 5612762962 (mod 9663676416), clock 30, endpoint 675053453 + 1162261467 z. -/
def route778 : Chain :=
  ⟨⟨5612762962, 9663676416⟩, 30, [], 30⟩

theorem line778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5612762962 9663676416 :=
  path (face J) hinv route778 (by decide +kernel)

/-- n = 4872439 (mod 8388608): B = 5613049810 (mod 9663676416), clock 30, endpoint 75009773 + 129140163 z. -/
def route779 : Chain :=
  ⟨⟨5613049810, 9663676416⟩, 30, [], 30⟩

theorem line779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5613049810 9663676416 :=
  path (face J) hinv route779 (by decide +kernel)

/-- n = 4872631 (mod 8388608): B = 5613270994 (mod 9663676416), clock 30, endpoint 675114554 + 1162261467 z. -/
def route780 : Chain :=
  ⟨⟨5613270994, 9663676416⟩, 30, [], 30⟩

theorem line780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5613270994 9663676416 :=
  path (face J) hinv route780 (by decide +kernel)

/-- n = 4872798 (mod 8388608): B = 5613463378 (mod 9663676416), clock 30, endpoint 675137693 + 1162261467 z. -/
def route781 : Chain :=
  ⟨⟨5613463378, 9663676416⟩, 30, [], 30⟩

theorem line781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5613463378 9663676416 :=
  path (face J) hinv route781 (by decide +kernel)

/-- n = 4873420 (mod 8388608): B = 5614179922 (mod 9663676416), clock 30, endpoint 75024875 + 129140163 z. -/
def route782 : Chain :=
  ⟨⟨5614179922, 9663676416⟩, 30, [], 30⟩

theorem line782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5614179922 9663676416 :=
  path (face J) hinv route782 (by decide +kernel)

/-- n = 4873541 (mod 8388608): B = 5614319314 (mod 9663676416), clock 30, endpoint 75026738 + 129140163 z. -/
def route783 : Chain :=
  ⟨⟨5614319314, 9663676416⟩, 30, [], 30⟩

theorem line783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5614319314 9663676416 :=
  path (face J) hinv route783 (by decide +kernel)

/-- n = 4873767 (mod 8388608): B = 5614579666 (mod 9663676416), clock 30, endpoint 225090650 + 387420489 z. -/
def route784 : Chain :=
  ⟨⟨5614579666, 9663676416⟩, 30, [], 30⟩

theorem line784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5614579666 9663676416 :=
  path (face J) hinv route784 (by decide +kernel)

/-- n = 4873874 (mod 8388608): B = 5614702930 (mod 9663676416), clock 30, endpoint 18232742891 + 31381059609 z. -/
def route785 : Chain :=
  ⟨⟨5614702930, 9663676416⟩, 30, [], 30⟩

theorem line785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5614702930 9663676416 :=
  path (face J) hinv route785 (by decide +kernel)

/-- n = 4874128 (mod 8388608): B = 5614995538 (mod 9663676416), clock 30, endpoint 675321968 + 1162261467 z. -/
def route786 : Chain :=
  ⟨⟨5614995538, 9663676416⟩, 30, [], 30⟩

theorem line786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5614995538 9663676416 :=
  path (face J) hinv route786 (by decide +kernel)

/-- n = 4874283 (mod 8388608): B = 5615174098 (mod 9663676416), clock 30, endpoint 675343442 + 1162261467 z. -/
def route787 : Chain :=
  ⟨⟨5615174098, 9663676416⟩, 30, [], 30⟩

theorem line787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5615174098 9663676416 :=
  path (face J) hinv route787 (by decide +kernel)

/-- n = 4874294 (mod 8388608): B = 5615186770 (mod 9663676416), clock 30, endpoint 75038330 + 129140163 z. -/
def route788 : Chain :=
  ⟨⟨5615186770, 9663676416⟩, 30, [], 30⟩

theorem line788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5615186770 9663676416 :=
  path (face J) hinv route788 (by decide +kernel)

/-- n = 4874582 (mod 8388608): B = 5615518546 (mod 9663676416), clock 30, endpoint 675384869 + 1162261467 z. -/
def route789 : Chain :=
  ⟨⟨5615518546, 9663676416⟩, 30, [], 30⟩

theorem line789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5615518546 9663676416 :=
  path (face J) hinv route789 (by decide +kernel)

/-- n = 4875394 (mod 8388608): B = 5616453970 (mod 9663676416), clock 30, endpoint 2026492121 + 3486784401 z. -/
def route790 : Chain :=
  ⟨⟨5616453970, 9663676416⟩, 30, [], 30⟩

theorem line790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5616453970 9663676416 :=
  path (face J) hinv route790 (by decide +kernel)

/-- n = 4876016 (mod 8388608): B = 5617170514 (mod 9663676416), clock 30, endpoint 225194519 + 387420489 z. -/
def route791 : Chain :=
  ⟨⟨5617170514, 9663676416⟩, 30, [], 30⟩

theorem line791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5617170514 9663676416 :=
  path (face J) hinv route791 (by decide +kernel)

/-- n = 4876895 (mod 8388608): B = 5618183122 (mod 9663676416), clock 30, endpoint 675705341 + 1162261467 z. -/
def route792 : Chain :=
  ⟨⟨5618183122, 9663676416⟩, 30, [], 30⟩

theorem line792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5618183122 9663676416 :=
  path (face J) hinv route792 (by decide +kernel)

/-- n = 4877270 (mod 8388608): B = 5618615122 (mod 9663676416), clock 30, endpoint 225252434 + 387420489 z. -/
def route793 : Chain :=
  ⟨⟨5618615122, 9663676416⟩, 30, [], 30⟩

theorem line793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5618615122 9663676416 :=
  path (face J) hinv route793 (by decide +kernel)

/-- n = 4877733 (mod 8388608): B = 5619148498 (mod 9663676416), clock 30, endpoint 225273818 + 387420489 z. -/
def route794 : Chain :=
  ⟨⟨5619148498, 9663676416⟩, 30, [], 30⟩

theorem line794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5619148498 9663676416 :=
  path (face J) hinv route794 (by decide +kernel)

/-- n = 4878201 (mod 8388608): B = 5619687634 (mod 9663676416), clock 30, endpoint 25032827 + 43046721 z. -/
def route795 : Chain :=
  ⟨⟨5619687634, 9663676416⟩, 30, [], 30⟩

theorem line795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5619687634 9663676416 :=
  path (face J) hinv route795 (by decide +kernel)

/-- n = 4878519 (mod 8388608): B = 5620053970 (mod 9663676416), clock 30, endpoint 675930350 + 1162261467 z. -/
def route796 : Chain :=
  ⟨⟨5620053970, 9663676416⟩, 30, [], 30⟩

theorem line796 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5620053970 9663676416 :=
  path (face J) hinv route796 (by decide +kernel)

/-- n = 4878707 (mod 8388608): B = 5620270546 (mod 9663676416), clock 30, endpoint 225318800 + 387420489 z. -/
def route797 : Chain :=
  ⟨⟨5620270546, 9663676416⟩, 30, [], 30⟩

theorem line797 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5620270546 9663676416 :=
  path (face J) hinv route797 (by decide +kernel)

/-- n = 4878833 (mod 8388608): B = 5620415698 (mod 9663676416), clock 30, endpoint 675973856 + 1162261467 z. -/
def route798 : Chain :=
  ⟨⟨5620415698, 9663676416⟩, 30, [], 30⟩

theorem line798 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5620415698 9663676416 :=
  path (face J) hinv route798 (by decide +kernel)

/-- n = 4879019 (mod 8388608): B = 5620629970 (mod 9663676416), clock 30, endpoint 225333209 + 387420489 z. -/
def route799 : Chain :=
  ⟨⟨5620629970, 9663676416⟩, 30, [], 30⟩

theorem line799 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5620629970 9663676416 :=
  path (face J) hinv route799 (by decide +kernel)

/-- n = 4879279 (mod 8388608): B = 5620929490 (mod 9663676416), clock 30, endpoint 676035650 + 1162261467 z. -/
def route800 : Chain :=
  ⟨⟨5620929490, 9663676416⟩, 30, [], 30⟩

theorem line800 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5620929490 9663676416 :=
  path (face J) hinv route800 (by decide +kernel)

/-- n = 4879464 (mod 8388608): B = 5621142610 (mod 9663676416), clock 30, endpoint 676061282 + 1162261467 z. -/
def route801 : Chain :=
  ⟨⟨5621142610, 9663676416⟩, 30, [], 30⟩

theorem line801 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5621142610 9663676416 :=
  path (face J) hinv route801 (by decide +kernel)

/-- n = 4879475 (mod 8388608): B = 5621155282 (mod 9663676416), clock 30, endpoint 225354269 + 387420489 z. -/
def route802 : Chain :=
  ⟨⟨5621155282, 9663676416⟩, 30, [], 30⟩

theorem line802 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5621155282 9663676416 :=
  path (face J) hinv route802 (by decide +kernel)

/-- n = 4879502 (mod 8388608): B = 5621186386 (mod 9663676416), clock 30, endpoint 676066547 + 1162261467 z. -/
def route803 : Chain :=
  ⟨⟨5621186386, 9663676416⟩, 30, [], 30⟩

theorem line803 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5621186386 9663676416 :=
  path (face J) hinv route803 (by decide +kernel)

/-- n = 4880127 (mod 8388608): B = 5621906386 (mod 9663676416), clock 30, endpoint 225384383 + 387420489 z. -/
def route804 : Chain :=
  ⟨⟨5621906386, 9663676416⟩, 30, [], 30⟩

theorem line804 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5621906386 9663676416 :=
  path (face J) hinv route804 (by decide +kernel)

/-- n = 4880376 (mod 8388608): B = 5622193234 (mod 9663676416), clock 30, endpoint 676187642 + 1162261467 z. -/
def route805 : Chain :=
  ⟨⟨5622193234, 9663676416⟩, 30, [], 30⟩

theorem line805 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5622193234 9663676416 :=
  path (face J) hinv route805 (by decide +kernel)

/-- n = 4880485 (mod 8388608): B = 5622318802 (mod 9663676416), clock 30, endpoint 676202744 + 1162261467 z. -/
def route806 : Chain :=
  ⟨⟨5622318802, 9663676416⟩, 30, [], 30⟩

theorem line806 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5622318802 9663676416 :=
  path (face J) hinv route806 (by decide +kernel)

/-- n = 4880642 (mod 8388608): B = 5622499666 (mod 9663676416), clock 30, endpoint 676224497 + 1162261467 z. -/
def route807 : Chain :=
  ⟨⟨5622499666, 9663676416⟩, 30, [], 30⟩

theorem line807 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5622499666 9663676416 :=
  path (face J) hinv route807 (by decide +kernel)

/-- n = 4880714 (mod 8388608): B = 5622582610 (mod 9663676416), clock 30, endpoint 225411491 + 387420489 z. -/
def route808 : Chain :=
  ⟨⟨5622582610, 9663676416⟩, 30, [], 30⟩

theorem line808 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5622582610 9663676416 :=
  path (face J) hinv route808 (by decide +kernel)

/-- n = 4880999 (mod 8388608): B = 5622910930 (mod 9663676416), clock 30, endpoint 676273961 + 1162261467 z. -/
def route809 : Chain :=
  ⟨⟨5622910930, 9663676416⟩, 30, [], 30⟩

theorem line809 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5622910930 9663676416 :=
  path (face J) hinv route809 (by decide +kernel)

/-- n = 4881208 (mod 8388608): B = 5623151698 (mod 9663676416), clock 30, endpoint 225434306 + 387420489 z. -/
def route810 : Chain :=
  ⟨⟨5623151698, 9663676416⟩, 30, [], 30⟩

theorem line810 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5623151698 9663676416 :=
  path (face J) hinv route810 (by decide +kernel)

/-- n = 4881417 (mod 8388608): B = 5623392466 (mod 9663676416), clock 30, endpoint 676331876 + 1162261467 z. -/
def route811 : Chain :=
  ⟨⟨5623392466, 9663676416⟩, 30, [], 30⟩

theorem line811 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5623392466 9663676416 :=
  path (face J) hinv route811 (by decide +kernel)

/-- n = 4881987 (mod 8388608): B = 5624049106 (mod 9663676416), clock 30, endpoint 676410851 + 1162261467 z. -/
def route812 : Chain :=
  ⟨⟨5624049106, 9663676416⟩, 30, [], 30⟩

theorem line812 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5624049106 9663676416 :=
  path (face J) hinv route812 (by decide +kernel)

/-- n = 4882011 (mod 8388608): B = 5624076754 (mod 9663676416), clock 30, endpoint 225471392 + 387420489 z. -/
def route813 : Chain :=
  ⟨⟨5624076754, 9663676416⟩, 30, [], 30⟩

theorem line813 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5624076754 9663676416 :=
  path (face J) hinv route813 (by decide +kernel)

/-- n = 4882381 (mod 8388608): B = 5624502994 (mod 9663676416), clock 30, endpoint 75162827 + 129140163 z. -/
def route814 : Chain :=
  ⟨⟨5624502994, 9663676416⟩, 30, [], 30⟩

theorem line814 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5624502994 9663676416 :=
  path (face J) hinv route814 (by decide +kernel)

/-- n = 4882462 (mod 8388608): B = 5624596306 (mod 9663676416), clock 30, endpoint 225492221 + 387420489 z. -/
def route815 : Chain :=
  ⟨⟨5624596306, 9663676416⟩, 30, [], 30⟩

theorem line815 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5624596306 9663676416 :=
  path (face J) hinv route815 (by decide +kernel)

/-- n = 4882699 (mod 8388608): B = 5624869330 (mod 9663676416), clock 30, endpoint 75167723 + 129140163 z. -/
def route816 : Chain :=
  ⟨⟨5624869330, 9663676416⟩, 30, [], 30⟩

theorem line816 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5624869330 9663676416 :=
  path (face J) hinv route816 (by decide +kernel)

/-- n = 4883397 (mod 8388608): B = 5625673426 (mod 9663676416), clock 30, endpoint 75178469 + 129140163 z. -/
def route817 : Chain :=
  ⟨⟨5625673426, 9663676416⟩, 30, [], 30⟩

theorem line817 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5625673426 9663676416 :=
  path (face J) hinv route817 (by decide +kernel)

/-- n = 4884693 (mod 8388608): B = 5627166418 (mod 9663676416), clock 30, endpoint 676785773 + 1162261467 z. -/
def route818 : Chain :=
  ⟨⟨5627166418, 9663676416⟩, 30, [], 30⟩

theorem line818 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5627166418 9663676416 :=
  path (face J) hinv route818 (by decide +kernel)

/-- n = 4884757 (mod 8388608): B = 5627240146 (mod 9663676416), clock 30, endpoint 225598214 + 387420489 z. -/
def route819 : Chain :=
  ⟨⟨5627240146, 9663676416⟩, 30, [], 30⟩

theorem line819 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5627240146 9663676416 :=
  path (face J) hinv route819 (by decide +kernel)

/-- n = 4884887 (mod 8388608): B = 5627389906 (mod 9663676416), clock 30, endpoint 2030437955 + 3486784401 z. -/
def route820 : Chain :=
  ⟨⟨5627389906, 9663676416⟩, 30, [], 30⟩

theorem line820 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5627389906 9663676416 :=
  path (face J) hinv route820 (by decide +kernel)

/-- n = 4885350 (mod 8388608): B = 5627923282 (mod 9663676416), clock 30, endpoint 225625601 + 387420489 z. -/
def route821 : Chain :=
  ⟨⟨5627923282, 9663676416⟩, 30, [], 30⟩

theorem line821 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5627923282 9663676416 :=
  path (face J) hinv route821 (by decide +kernel)

/-- n = 4885450 (mod 8388608): B = 5628038482 (mod 9663676416), clock 30, endpoint 676890656 + 1162261467 z. -/
def route822 : Chain :=
  ⟨⟨5628038482, 9663676416⟩, 30, [], 30⟩

theorem line822 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5628038482 9663676416 :=
  path (face J) hinv route822 (by decide +kernel)

/-- n = 4886008 (mod 8388608): B = 5628681298 (mod 9663676416), clock 30, endpoint 676967969 + 1162261467 z. -/
def route823 : Chain :=
  ⟨⟨5628681298, 9663676416⟩, 30, [], 30⟩

theorem line823 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5628681298 9663676416 :=
  path (face J) hinv route823 (by decide +kernel)

/-- n = 4886125 (mod 8388608): B = 5628816082 (mod 9663676416), clock 30, endpoint 25073489 + 43046721 z. -/
def route824 : Chain :=
  ⟨⟨5628816082, 9663676416⟩, 30, [], 30⟩

theorem line824 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5628816082 9663676416 :=
  path (face J) hinv route824 (by decide +kernel)

/-- n = 4886255 (mod 8388608): B = 5628965842 (mod 9663676416), clock 30, endpoint 2031006575 + 3486784401 z. -/
def route825 : Chain :=
  ⟨⟨5628965842, 9663676416⟩, 30, [], 30⟩

theorem line825 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5628965842 9663676416 :=
  path (face J) hinv route825 (by decide +kernel)

/-- n = 4886482 (mod 8388608): B = 5629227346 (mod 9663676416), clock 30, endpoint 677033642 + 1162261467 z. -/
def route826 : Chain :=
  ⟨⟨5629227346, 9663676416⟩, 30, [], 30⟩

theorem line826 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5629227346 9663676416 :=
  path (face J) hinv route826 (by decide +kernel)

/-- n = 4886840 (mod 8388608): B = 5629639762 (mod 9663676416), clock 30, endpoint 225694415 + 387420489 z. -/
def route827 : Chain :=
  ⟨⟨5629639762, 9663676416⟩, 30, [], 30⟩

theorem line827 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5629639762 9663676416 :=
  path (face J) hinv route827 (by decide +kernel)

/-- n = 4887498 (mod 8388608): B = 5630397778 (mod 9663676416), clock 30, endpoint 6094569701 + 10460353203 z. -/
def route828 : Chain :=
  ⟨⟨5630397778, 9663676416⟩, 30, [], 30⟩

theorem line828 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5630397778 9663676416 :=
  path (face J) hinv route828 (by decide +kernel)

/-- n = 4888026 (mod 8388608): B = 5631006034 (mod 9663676416), clock 30, endpoint 2031742700 + 3486784401 z. -/
def route829 : Chain :=
  ⟨⟨5631006034, 9663676416⟩, 30, [], 30⟩

theorem line829 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5631006034 9663676416 :=
  path (face J) hinv route829 (by decide +kernel)

/-- n = 4888425 (mod 8388608): B = 5631465682 (mod 9663676416), clock 30, endpoint 677302850 + 1162261467 z. -/
def route830 : Chain :=
  ⟨⟨5631465682, 9663676416⟩, 30, [], 30⟩

theorem line830 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5631465682 9663676416 :=
  path (face J) hinv route830 (by decide +kernel)

/-- n = 4888691 (mod 8388608): B = 5631772114 (mod 9663676416), clock 30, endpoint 677339705 + 1162261467 z. -/
def route831 : Chain :=
  ⟨⟨5631772114, 9663676416⟩, 30, [], 30⟩

theorem line831 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5631772114 9663676416 :=
  path (face J) hinv route831 (by decide +kernel)

/-- n = 4889158 (mod 8388608): B = 5632310098 (mod 9663676416), clock 30, endpoint 225801470 + 387420489 z. -/
def route832 : Chain :=
  ⟨⟨5632310098, 9663676416⟩, 30, [], 30⟩

theorem line832 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5632310098 9663676416 :=
  path (face J) hinv route832 (by decide +kernel)

/-- n = 4889221 (mod 8388608): B = 5632382674 (mod 9663676416), clock 30, endpoint 75268127 + 129140163 z. -/
def route833 : Chain :=
  ⟨⟨5632382674, 9663676416⟩, 30, [], 30⟩

theorem line833 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5632382674 9663676416 :=
  path (face J) hinv route833 (by decide +kernel)

/-- n = 4889859 (mod 8388608): B = 5633117650 (mod 9663676416), clock 30, endpoint 677501534 + 1162261467 z. -/
def route834 : Chain :=
  ⟨⟨5633117650, 9663676416⟩, 30, [], 30⟩

theorem line834 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5633117650 9663676416 :=
  path (face J) hinv route834 (by decide +kernel)

/-- n = 4890126 (mod 8388608): B = 5633425234 (mod 9663676416), clock 30, endpoint 75282059 + 129140163 z. -/
def route835 : Chain :=
  ⟨⟨5633425234, 9663676416⟩, 30, [], 30⟩

theorem line835 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5633425234 9663676416 :=
  path (face J) hinv route835 (by decide +kernel)

/-- n = 4890186 (mod 8388608): B = 5633494354 (mod 9663676416), clock 30, endpoint 677546840 + 1162261467 z. -/
def route836 : Chain :=
  ⟨⟨5633494354, 9663676416⟩, 30, [], 30⟩

theorem line836 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5633494354 9663676416 :=
  path (face J) hinv route836 (by decide +kernel)

/-- n = 4890680 (mod 8388608): B = 5634063442 (mod 9663676416), clock 30, endpoint 677615285 + 1162261467 z. -/
def route837 : Chain :=
  ⟨⟨5634063442, 9663676416⟩, 30, [], 30⟩

theorem line837 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5634063442 9663676416 :=
  path (face J) hinv route837 (by decide +kernel)

/-- n = 4891022 (mod 8388608): B = 5634457426 (mod 9663676416), clock 30, endpoint 677662670 + 1162261467 z. -/
def route838 : Chain :=
  ⟨⟨5634457426, 9663676416⟩, 30, [], 30⟩

theorem line838 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5634457426 9663676416 :=
  path (face J) hinv route838 (by decide +kernel)

/-- n = 4891038 (mod 8388608): B = 5634475858 (mod 9663676416), clock 30, endpoint 75296099 + 129140163 z. -/
def route839 : Chain :=
  ⟨⟨5634475858, 9663676416⟩, 30, [], 30⟩

theorem line839 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5634475858 9663676416 :=
  path (face J) hinv route839 (by decide +kernel)

/-- n = 4891530 (mod 8388608): B = 5635042642 (mod 9663676416), clock 30, endpoint 2033199164 + 3486784401 z. -/
def route840 : Chain :=
  ⟨⟨5635042642, 9663676416⟩, 30, [], 30⟩

theorem line840 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5635042642 9663676416 :=
  path (face J) hinv route840 (by decide +kernel)

/-- n = 4892254 (mod 8388608): B = 5635876690 (mod 9663676416), clock 30, endpoint 75314819 + 129140163 z. -/
def route841 : Chain :=
  ⟨⟨5635876690, 9663676416⟩, 30, [], 30⟩

theorem line841 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5635876690 9663676416 :=
  path (face J) hinv route841 (by decide +kernel)

/-- n = 4892378 (mod 8388608): B = 5636019538 (mod 9663676416), clock 30, endpoint 2033551640 + 3486784401 z. -/
def route842 : Chain :=
  ⟨⟨5636019538, 9663676416⟩, 30, [], 30⟩

theorem line842 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5636019538 9663676416 :=
  path (face J) hinv route842 (by decide +kernel)

/-- n = 4892923 (mod 8388608): B = 5636647378 (mod 9663676416), clock 30, endpoint 25108373 + 43046721 z. -/
def route843 : Chain :=
  ⟨⟨5636647378, 9663676416⟩, 30, [], 30⟩

theorem line843 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5636647378 9663676416 :=
  path (face J) hinv route843 (by decide +kernel)

/-- n = 4892926 (mod 8388608): B = 5636650834 (mod 9663676416), clock 30, endpoint 2033779421 + 3486784401 z. -/
def route844 : Chain :=
  ⟨⟨5636650834, 9663676416⟩, 30, [], 30⟩

theorem line844 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5636650834 9663676416 :=
  path (face J) hinv route844 (by decide +kernel)

/-- n = 4893491 (mod 8388608): B = 5637301714 (mod 9663676416), clock 30, endpoint 2034014267 + 3486784401 z. -/
def route845 : Chain :=
  ⟨⟨5637301714, 9663676416⟩, 30, [], 30⟩

theorem line845 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5637301714 9663676416 :=
  path (face J) hinv route845 (by decide +kernel)

/-- n = 4894291 (mod 8388608): B = 5638223314 (mod 9663676416), clock 30, endpoint 25115393 + 43046721 z. -/
def route846 : Chain :=
  ⟨⟨5638223314, 9663676416⟩, 30, [], 30⟩

theorem line846 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5638223314 9663676416 :=
  path (face J) hinv route846 (by decide +kernel)

/-- n = 4894323 (mod 8388608): B = 5638260178 (mod 9663676416), clock 30, endpoint 678120032 + 1162261467 z. -/
def route847 : Chain :=
  ⟨⟨5638260178, 9663676416⟩, 30, [], 30⟩

theorem line847 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5638260178 9663676416 :=
  path (face J) hinv route847 (by decide +kernel)

/-- n = 4894526 (mod 8388608): B = 5638494034 (mod 9663676416), clock 30, endpoint 25116599 + 43046721 z. -/
def route848 : Chain :=
  ⟨⟨5638494034, 9663676416⟩, 30, [], 30⟩

theorem line848 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5638494034 9663676416 :=
  path (face J) hinv route848 (by decide +kernel)

/-- n = 4895041 (mod 8388608): B = 5639087314 (mod 9663676416), clock 30, endpoint 226073171 + 387420489 z. -/
def route849 : Chain :=
  ⟨⟨5639087314, 9663676416⟩, 30, [], 30⟩

theorem line849 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5639087314 9663676416 :=
  path (face J) hinv route849 (by decide +kernel)

/-- n = 4895182 (mod 8388608): B = 5639249746 (mod 9663676416), clock 30, endpoint 678239048 + 1162261467 z. -/
def route850 : Chain :=
  ⟨⟨5639249746, 9663676416⟩, 30, [], 30⟩

theorem line850 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5639249746 9663676416 :=
  path (face J) hinv route850 (by decide +kernel)

/-- n = 4895223 (mod 8388608): B = 5639296978 (mod 9663676416), clock 30, endpoint 226081577 + 387420489 z. -/
def route851 : Chain :=
  ⟨⟨5639296978, 9663676416⟩, 30, [], 30⟩

theorem line851 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5639296978 9663676416 :=
  path (face J) hinv route851 (by decide +kernel)

/-- n = 4895514 (mod 8388608): B = 5639632210 (mod 9663676416), clock 30, endpoint 678285047 + 1162261467 z. -/
def route852 : Chain :=
  ⟨⟨5639632210, 9663676416⟩, 30, [], 30⟩

theorem line852 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5639632210 9663676416 :=
  path (face J) hinv route852 (by decide +kernel)

/-- n = 4895717 (mod 8388608): B = 5639866066 (mod 9663676416), clock 30, endpoint 226104392 + 387420489 z. -/
def route853 : Chain :=
  ⟨⟨5639866066, 9663676416⟩, 30, [], 30⟩

theorem line853 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5639866066 9663676416 :=
  path (face J) hinv route853 (by decide +kernel)

/-- n = 4896021 (mod 8388608): B = 5640216274 (mod 9663676416), clock 30, endpoint 226118432 + 387420489 z. -/
def route854 : Chain :=
  ⟨⟨5640216274, 9663676416⟩, 30, [], 30⟩

theorem line854 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5640216274 9663676416 :=
  path (face J) hinv route854 (by decide +kernel)

/-- n = 4896056 (mod 8388608): B = 5640256594 (mod 9663676416), clock 30, endpoint 678360143 + 1162261467 z. -/
def route855 : Chain :=
  ⟨⟨5640256594, 9663676416⟩, 30, [], 30⟩

theorem line855 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5640256594 9663676416 :=
  path (face J) hinv route855 (by decide +kernel)

/-- n = 4896174 (mod 8388608): B = 5640392530 (mod 9663676416), clock 30, endpoint 2035129475 + 3486784401 z. -/
def route856 : Chain :=
  ⟨⟨5640392530, 9663676416⟩, 30, [], 30⟩

theorem line856 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5640392530 9663676416 :=
  path (face J) hinv route856 (by decide +kernel)

/-- n = 4896218 (mod 8388608): B = 5640443218 (mod 9663676416), clock 30, endpoint 2035147763 + 3486784401 z. -/
def route857 : Chain :=
  ⟨⟨5640443218, 9663676416⟩, 30, [], 30⟩

theorem line857 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5640443218 9663676416 :=
  path (face J) hinv route857 (by decide +kernel)

/-- n = 4896598 (mod 8388608): B = 5640880978 (mod 9663676416), clock 30, endpoint 2035305713 + 3486784401 z. -/
def route858 : Chain :=
  ⟨⟨5640880978, 9663676416⟩, 30, [], 30⟩

theorem line858 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5640880978 9663676416 :=
  path (face J) hinv route858 (by decide +kernel)

/-- n = 4896603 (mod 8388608): B = 5640886738 (mod 9663676416), clock 30, endpoint 678435932 + 1162261467 z. -/
def route859 : Chain :=
  ⟨⟨5640886738, 9663676416⟩, 30, [], 30⟩

theorem line859 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5640886738 9663676416 :=
  path (face J) hinv route859 (by decide +kernel)

/-- n = 4896821 (mod 8388608): B = 5641137874 (mod 9663676416), clock 30, endpoint 75385127 + 129140163 z. -/
def route860 : Chain :=
  ⟨⟨5641137874, 9663676416⟩, 30, [], 30⟩

theorem line860 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5641137874 9663676416 :=
  path (face J) hinv route860 (by decide +kernel)

/-- n = 4896920 (mod 8388608): B = 5641251922 (mod 9663676416), clock 30, endpoint 678479852 + 1162261467 z. -/
def route861 : Chain :=
  ⟨⟨5641251922, 9663676416⟩, 30, [], 30⟩

theorem line861 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5641251922 9663676416 :=
  path (face J) hinv route861 (by decide +kernel)

/-- n = 4897511 (mod 8388608): B = 5641932754 (mod 9663676416), clock 30, endpoint 226187246 + 387420489 z. -/
def route862 : Chain :=
  ⟨⟨5641932754, 9663676416⟩, 30, [], 30⟩

theorem line862 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5641932754 9663676416 :=
  path (face J) hinv route862 (by decide +kernel)

/-- n = 4897619 (mod 8388608): B = 5642057170 (mod 9663676416), clock 30, endpoint 75397412 + 129140163 z. -/
def route863 : Chain :=
  ⟨⟨5642057170, 9663676416⟩, 30, [], 30⟩

theorem line863 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5642057170 9663676416 :=
  path (face J) hinv route863 (by decide +kernel)

/-- n = 4897669 (mod 8388608): B = 5642114770 (mod 9663676416), clock 30, endpoint 226194545 + 387420489 z. -/
def route864 : Chain :=
  ⟨⟨5642114770, 9663676416⟩, 30, [], 30⟩

theorem line864 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5642114770 9663676416 :=
  path (face J) hinv route864 (by decide +kernel)

/-- n = 4898408 (mod 8388608): B = 5642966098 (mod 9663676416), clock 30, endpoint 226228673 + 387420489 z. -/
def route865 : Chain :=
  ⟨⟨5642966098, 9663676416⟩, 30, [], 30⟩

theorem line865 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5642966098 9663676416 :=
  path (face J) hinv route865 (by decide +kernel)

/-- n = 4898533 (mod 8388608): B = 5643110098 (mod 9663676416), clock 30, endpoint 678703337 + 1162261467 z. -/
def route866 : Chain :=
  ⟨⟨5643110098, 9663676416⟩, 30, [], 30⟩

theorem line866 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5643110098 9663676416 :=
  path (face J) hinv route866 (by decide +kernel)

/-- n = 4898631 (mod 8388608): B = 5643222994 (mod 9663676416), clock 30, endpoint 75412991 + 129140163 z. -/
def route867 : Chain :=
  ⟨⟨5643222994, 9663676416⟩, 30, [], 30⟩

theorem line867 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5643222994 9663676416 :=
  path (face J) hinv route867 (by decide +kernel)

/-- n = 4898695 (mod 8388608): B = 5643296722 (mod 9663676416), clock 30, endpoint 226241930 + 387420489 z. -/
def route868 : Chain :=
  ⟨⟨5643296722, 9663676416⟩, 30, [], 30⟩

theorem line868 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5643296722 9663676416 :=
  path (face J) hinv route868 (by decide +kernel)

/-- n = 4898731 (mod 8388608): B = 5643338194 (mod 9663676416), clock 30, endpoint 678730772 + 1162261467 z. -/
def route869 : Chain :=
  ⟨⟨5643338194, 9663676416⟩, 30, [], 30⟩

theorem line869 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5643338194 9663676416 :=
  path (face J) hinv route869 (by decide +kernel)

/-- n = 4898873 (mod 8388608): B = 5643501778 (mod 9663676416), clock 30, endpoint 75416717 + 129140163 z. -/
def route870 : Chain :=
  ⟨⟨5643501778, 9663676416⟩, 30, [], 30⟩

theorem line870 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5643501778 9663676416 :=
  path (face J) hinv route870 (by decide +kernel)

/-- n = 4898887 (mod 8388608): B = 5643517906 (mod 9663676416), clock 30, endpoint 75416933 + 129140163 z. -/
def route871 : Chain :=
  ⟨⟨5643517906, 9663676416⟩, 30, [], 30⟩

theorem line871 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5643517906 9663676416 :=
  path (face J) hinv route871 (by decide +kernel)

/-- n = 4899137 (mod 8388608): B = 5643805906 (mod 9663676416), clock 30, endpoint 226262342 + 387420489 z. -/
def route872 : Chain :=
  ⟨⟨5643805906, 9663676416⟩, 30, [], 30⟩

theorem line872 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5643805906 9663676416 :=
  path (face J) hinv route872 (by decide +kernel)

/-- n = 4899422 (mod 8388608): B = 5644134226 (mod 9663676416), clock 30, endpoint 2036479529 + 3486784401 z. -/
def route873 : Chain :=
  ⟨⟨5644134226, 9663676416⟩, 30, [], 30⟩

theorem line873 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5644134226 9663676416 :=
  path (face J) hinv route873 (by decide +kernel)

/-- n = 4899593 (mod 8388608): B = 5644331218 (mod 9663676416), clock 30, endpoint 226283402 + 387420489 z. -/
def route874 : Chain :=
  ⟨⟨5644331218, 9663676416⟩, 30, [], 30⟩

theorem line874 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5644331218 9663676416 :=
  path (face J) hinv route874 (by decide +kernel)

/-- n = 4900686 (mod 8388608): B = 5645590354 (mod 9663676416), clock 30, endpoint 2037004919 + 3486784401 z. -/
def route875 : Chain :=
  ⟨⟨5645590354, 9663676416⟩, 30, [], 30⟩

theorem line875 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5645590354 9663676416 :=
  path (face J) hinv route875 (by decide +kernel)

/-- n = 4900783 (mod 8388608): B = 5645702098 (mod 9663676416), clock 30, endpoint 679015082 + 1162261467 z. -/
def route876 : Chain :=
  ⟨⟨5645702098, 9663676416⟩, 30, [], 30⟩

theorem line876 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5645702098 9663676416 :=
  path (face J) hinv route876 (by decide +kernel)

/-- n = 4901037 (mod 8388608): B = 5645994706 (mod 9663676416), clock 30, endpoint 226350092 + 387420489 z. -/
def route877 : Chain :=
  ⟨⟨5645994706, 9663676416⟩, 30, [], 30⟩

theorem line877 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5645994706 9663676416 :=
  path (face J) hinv route877 (by decide +kernel)

/-- n = 4901206 (mod 8388608): B = 5646189394 (mod 9663676416), clock 30, endpoint 679073687 + 1162261467 z. -/
def route878 : Chain :=
  ⟨⟨5646189394, 9663676416⟩, 30, [], 30⟩

theorem line878 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5646189394 9663676416 :=
  path (face J) hinv route878 (by decide +kernel)

/-- n = 4901258 (mod 8388608): B = 5646249298 (mod 9663676416), clock 30, endpoint 226360298 + 387420489 z. -/
def route879 : Chain :=
  ⟨⟨5646249298, 9663676416⟩, 30, [], 30⟩

theorem line879 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5646249298 9663676416 :=
  path (face J) hinv route879 (by decide +kernel)

/-- n = 4901426 (mod 8388608): B = 5646442834 (mod 9663676416), clock 30, endpoint 2037312506 + 3486784401 z. -/
def route880 : Chain :=
  ⟨⟨5646442834, 9663676416⟩, 30, [], 30⟩

theorem line880 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5646442834 9663676416 :=
  path (face J) hinv route880 (by decide +kernel)

/-- n = 4901694 (mod 8388608): B = 5646751570 (mod 9663676416), clock 30, endpoint 25153382 + 43046721 z. -/
def route881 : Chain :=
  ⟨⟨5646751570, 9663676416⟩, 30, [], 30⟩

theorem line881 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5646751570 9663676416 :=
  path (face J) hinv route881 (by decide +kernel)

/-- n = 4901797 (mod 8388608): B = 5646870226 (mod 9663676416), clock 30, endpoint 679155572 + 1162261467 z. -/
def route882 : Chain :=
  ⟨⟨5646870226, 9663676416⟩, 30, [], 30⟩

theorem line882 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5646870226 9663676416 :=
  path (face J) hinv route882 (by decide +kernel)

/-- n = 4901942 (mod 8388608): B = 5647037266 (mod 9663676416), clock 30, endpoint 226391888 + 387420489 z. -/
def route883 : Chain :=
  ⟨⟨5647037266, 9663676416⟩, 30, [], 30⟩

theorem line883 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5647037266 9663676416 :=
  path (face J) hinv route883 (by decide +kernel)

/-- n = 4902004 (mod 8388608): B = 5647108690 (mod 9663676416), clock 30, endpoint 679184252 + 1162261467 z. -/
def route884 : Chain :=
  ⟨⟨5647108690, 9663676416⟩, 30, [], 30⟩

theorem line884 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5647108690 9663676416 :=
  path (face J) hinv route884 (by decide +kernel)

/-- n = 4902672 (mod 8388608): B = 5647878226 (mod 9663676416), clock 30, endpoint 226425602 + 387420489 z. -/
def route885 : Chain :=
  ⟨⟨5647878226, 9663676416⟩, 30, [], 30⟩

theorem line885 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5647878226 9663676416 :=
  path (face J) hinv route885 (by decide +kernel)

/-- n = 4902773 (mod 8388608): B = 5647994578 (mod 9663676416), clock 30, endpoint 75476756 + 129140163 z. -/
def route886 : Chain :=
  ⟨⟨5647994578, 9663676416⟩, 30, [], 30⟩

theorem line886 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5647994578 9663676416 :=
  path (face J) hinv route886 (by decide +kernel)

/-- n = 4903006 (mod 8388608): B = 5648262994 (mod 9663676416), clock 30, endpoint 226441028 + 387420489 z. -/
def route887 : Chain :=
  ⟨⟨5648262994, 9663676416⟩, 30, [], 30⟩

theorem line887 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5648262994 9663676416 :=
  path (face J) hinv route887 (by decide +kernel)

/-- n = 4903356 (mod 8388608): B = 5648666194 (mod 9663676416), clock 30, endpoint 226457192 + 387420489 z. -/
def route888 : Chain :=
  ⟨⟨5648666194, 9663676416⟩, 30, [], 30⟩

theorem line888 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5648666194 9663676416 :=
  path (face J) hinv route888 (by decide +kernel)

/-- n = 4903432 (mod 8388608): B = 5648753746 (mod 9663676416), clock 30, endpoint 226460702 + 387420489 z. -/
def route889 : Chain :=
  ⟨⟨5648753746, 9663676416⟩, 30, [], 30⟩

theorem line889 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5648753746 9663676416 :=
  path (face J) hinv route889 (by decide +kernel)

/-- n = 4903571 (mod 8388608): B = 5648913874 (mod 9663676416), clock 30, endpoint 75489041 + 129140163 z. -/
def route890 : Chain :=
  ⟨⟨5648913874, 9663676416⟩, 30, [], 30⟩

theorem line890 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5648913874 9663676416 :=
  path (face J) hinv route890 (by decide +kernel)

/-- n = 4903892 (mod 8388608): B = 5649283666 (mod 9663676416), clock 30, endpoint 679445840 + 1162261467 z. -/
def route891 : Chain :=
  ⟨⟨5649283666, 9663676416⟩, 30, [], 30⟩

theorem line891 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5649283666 9663676416 :=
  path (face J) hinv route891 (by decide +kernel)

/-- n = 4904002 (mod 8388608): B = 5649410386 (mod 9663676416), clock 30, endpoint 226487027 + 387420489 z. -/
def route892 : Chain :=
  ⟨⟨5649410386, 9663676416⟩, 30, [], 30⟩

theorem line892 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5649410386 9663676416 :=
  path (face J) hinv route892 (by decide +kernel)

/-- n = 4904082 (mod 8388608): B = 5649502546 (mod 9663676416), clock 30, endpoint 679472165 + 1162261467 z. -/
def route893 : Chain :=
  ⟨⟨5649502546, 9663676416⟩, 30, [], 30⟩

theorem line893 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5649502546 9663676416 :=
  path (face J) hinv route893 (by decide +kernel)

/-- n = 4904257 (mod 8388608): B = 5649704146 (mod 9663676416), clock 30, endpoint 679496411 + 1162261467 z. -/
def route894 : Chain :=
  ⟨⟨5649704146, 9663676416⟩, 30, [], 30⟩

theorem line894 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5649704146 9663676416 :=
  path (face J) hinv route894 (by decide +kernel)

/-- n = 4904610 (mod 8388608): B = 5650110802 (mod 9663676416), clock 30, endpoint 226515107 + 387420489 z. -/
def route895 : Chain :=
  ⟨⟨5650110802, 9663676416⟩, 30, [], 30⟩

theorem line895 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5650110802 9663676416 :=
  path (face J) hinv route895 (by decide +kernel)

/-- n = 4904711 (mod 8388608): B = 5650227154 (mod 9663676416), clock 30, endpoint 75506591 + 129140163 z. -/
def route896 : Chain :=
  ⟨⟨5650227154, 9663676416⟩, 30, [], 30⟩

theorem line896 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5650227154 9663676416 :=
  path (face J) hinv route896 (by decide +kernel)

/-- n = 4904878 (mod 8388608): B = 5650419538 (mod 9663676416), clock 30, endpoint 6116242061 + 10460353203 z. -/
def route897 : Chain :=
  ⟨⟨5650419538, 9663676416⟩, 30, [], 30⟩

theorem line897 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5650419538 9663676416 :=
  path (face J) hinv route897 (by decide +kernel)

/-- n = 4904979 (mod 8388608): B = 5650535890 (mod 9663676416), clock 30, endpoint 679596446 + 1162261467 z. -/
def route898 : Chain :=
  ⟨⟨5650535890, 9663676416⟩, 30, [], 30⟩

theorem line898 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5650535890 9663676416 :=
  path (face J) hinv route898 (by decide +kernel)

/-- n = 4905043 (mod 8388608): B = 5650609618 (mod 9663676416), clock 30, endpoint 75511703 + 129140163 z. -/
def route899 : Chain :=
  ⟨⟨5650609618, 9663676416⟩, 30, [], 30⟩

theorem line899 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5650609618 9663676416 :=
  path (face J) hinv route899 (by decide +kernel)

/-- n = 4905203 (mod 8388608): B = 5650793938 (mod 9663676416), clock 30, endpoint 226542494 + 387420489 z. -/
def route900 : Chain :=
  ⟨⟨5650793938, 9663676416⟩, 30, [], 30⟩

theorem line900 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5650793938 9663676416 :=
  path (face J) hinv route900 (by decide +kernel)

/-- n = 4905598 (mod 8388608): B = 5651248978 (mod 9663676416), clock 30, endpoint 226560737 + 387420489 z. -/
def route901 : Chain :=
  ⟨⟨5651248978, 9663676416⟩, 30, [], 30⟩

theorem line901 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5651248978 9663676416 :=
  path (face J) hinv route901 (by decide +kernel)

/-- n = 4906039 (mod 8388608): B = 5651757010 (mod 9663676416), clock 30, endpoint 226581104 + 387420489 z. -/
def route902 : Chain :=
  ⟨⟨5651757010, 9663676416⟩, 30, [], 30⟩

theorem line902 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5651757010 9663676416 :=
  path (face J) hinv route902 (by decide +kernel)

/-- n = 4906426 (mod 8388608): B = 5652202834 (mod 9663676416), clock 30, endpoint 6118172372 + 10460353203 z. -/
def route903 : Chain :=
  ⟨⟨5652202834, 9663676416⟩, 30, [], 30⟩

theorem line903 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5652202834 9663676416 :=
  path (face J) hinv route903 (by decide +kernel)

/-- n = 4906626 (mod 8388608): B = 5652433234 (mod 9663676416), clock 30, endpoint 679824641 + 1162261467 z. -/
def route904 : Chain :=
  ⟨⟨5652433234, 9663676416⟩, 30, [], 30⟩

theorem line904 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5652433234 9663676416 :=
  path (face J) hinv route904 (by decide +kernel)

/-- n = 4907006 (mod 8388608): B = 5652870994 (mod 9663676416), clock 30, endpoint 679877291 + 1162261467 z. -/
def route905 : Chain :=
  ⟨⟨5652870994, 9663676416⟩, 30, [], 30⟩

theorem line905 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5652870994 9663676416 :=
  path (face J) hinv route905 (by decide +kernel)

/-- n = 4907805 (mod 8388608): B = 5653791442 (mod 9663676416), clock 30, endpoint 8394914 + 14348907 z. -/
def route906 : Chain :=
  ⟨⟨5653791442, 9663676416⟩, 30, [], 30⟩

theorem line906 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5653791442 9663676416 :=
  path (face J) hinv route906 (by decide +kernel)

/-- n = 4908084 (mod 8388608): B = 5654112850 (mod 9663676416), clock 30, endpoint 2040079952 + 3486784401 z. -/
def route907 : Chain :=
  ⟨⟨5654112850, 9663676416⟩, 30, [], 30⟩

theorem line907 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5654112850 9663676416 :=
  path (face J) hinv route907 (by decide +kernel)

/-- n = 4908179 (mod 8388608): B = 5654222290 (mod 9663676416), clock 30, endpoint 6120358319 + 10460353203 z. -/
def route908 : Chain :=
  ⟨⟨5654222290, 9663676416⟩, 30, [], 30⟩

theorem line908 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5654222290 9663676416 :=
  path (face J) hinv route908 (by decide +kernel)

/-- n = 4908226 (mod 8388608): B = 5654276434 (mod 9663676416), clock 30, endpoint 2040138974 + 3486784401 z. -/
def route909 : Chain :=
  ⟨⟨5654276434, 9663676416⟩, 30, [], 30⟩

theorem line909 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5654276434 9663676416 :=
  path (face J) hinv route909 (by decide +kernel)

/-- n = 4908304 (mod 8388608): B = 5654366290 (mod 9663676416), clock 30, endpoint 226685711 + 387420489 z. -/
def route910 : Chain :=
  ⟨⟨5654366290, 9663676416⟩, 30, [], 30⟩

theorem line910 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5654366290 9663676416 :=
  path (face J) hinv route910 (by decide +kernel)

/-- n = 4908646 (mod 8388608): B = 5654760274 (mod 9663676416), clock 30, endpoint 226701506 + 387420489 z. -/
def route911 : Chain :=
  ⟨⟨5654760274, 9663676416⟩, 30, [], 30⟩

theorem line911 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5654760274 9663676416 :=
  path (face J) hinv route911 (by decide +kernel)

/-- n = 4908896 (mod 8388608): B = 5655048274 (mod 9663676416), clock 30, endpoint 680139155 + 1162261467 z. -/
def route912 : Chain :=
  ⟨⟨5655048274, 9663676416⟩, 30, [], 30⟩

theorem line912 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5655048274 9663676416 :=
  path (face J) hinv route912 (by decide +kernel)

/-- n = 4909109 (mod 8388608): B = 5655293650 (mod 9663676416), clock 30, endpoint 226722890 + 387420489 z. -/
def route913 : Chain :=
  ⟨⟨5655293650, 9663676416⟩, 30, [], 30⟩

theorem line913 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5655293650 9663676416 :=
  path (face J) hinv route913 (by decide +kernel)

/-- n = 4909381 (mod 8388608): B = 5655606994 (mod 9663676416), clock 30, endpoint 25192829 + 43046721 z. -/
def route914 : Chain :=
  ⟨⟨5655606994, 9663676416⟩, 30, [], 30⟩

theorem line914 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5655606994 9663676416 :=
  path (face J) hinv route914 (by decide +kernel)

/-- n = 4909383 (mod 8388608): B = 5655609298 (mod 9663676416), clock 30, endpoint 226735544 + 387420489 z. -/
def route915 : Chain :=
  ⟨⟨5655609298, 9663676416⟩, 30, [], 30⟩

theorem line915 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5655609298 9663676416 :=
  path (face J) hinv route915 (by decide +kernel)

/-- n = 4910037 (mod 8388608): B = 5656362706 (mod 9663676416), clock 30, endpoint 226765748 + 387420489 z. -/
def route916 : Chain :=
  ⟨⟨5656362706, 9663676416⟩, 30, [], 30⟩

theorem line916 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5656362706 9663676416 :=
  path (face J) hinv route916 (by decide +kernel)

/-- n = 4910765 (mod 8388608): B = 5657201362 (mod 9663676416), clock 30, endpoint 226799372 + 387420489 z. -/
def route917 : Chain :=
  ⟨⟨5657201362, 9663676416⟩, 30, [], 30⟩

theorem line917 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5657201362 9663676416 :=
  path (face J) hinv route917 (by decide +kernel)

/-- n = 4911063 (mod 8388608): B = 5657544658 (mod 9663676416), clock 30, endpoint 226813133 + 387420489 z. -/
def route918 : Chain :=
  ⟨⟨5657544658, 9663676416⟩, 30, [], 30⟩

theorem line918 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5657544658 9663676416 :=
  path (face J) hinv route918 (by decide +kernel)

/-- n = 4911088 (mod 8388608): B = 5657573458 (mod 9663676416), clock 30, endpoint 75604763 + 129140163 z. -/
def route919 : Chain :=
  ⟨⟨5657573458, 9663676416⟩, 30, [], 30⟩

theorem line919 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5657573458 9663676416 :=
  path (face J) hinv route919 (by decide +kernel)

/-- n = 4911215 (mod 8388608): B = 5657719762 (mod 9663676416), clock 30, endpoint 226820153 + 387420489 z. -/
def route920 : Chain :=
  ⟨⟨5657719762, 9663676416⟩, 30, [], 30⟩

theorem line920 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5657719762 9663676416 :=
  path (face J) hinv route920 (by decide +kernel)

/-- n = 4911926 (mod 8388608): B = 5658538834 (mod 9663676416), clock 30, endpoint 680558969 + 1162261467 z. -/
def route921 : Chain :=
  ⟨⟨5658538834, 9663676416⟩, 30, [], 30⟩

theorem line921 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5658538834 9663676416 :=
  path (face J) hinv route921 (by decide +kernel)

/-- n = 4912082 (mod 8388608): B = 5658718546 (mod 9663676416), clock 30, endpoint 2041741748 + 3486784401 z. -/
def route922 : Chain :=
  ⟨⟨5658718546, 9663676416⟩, 30, [], 30⟩

theorem line922 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5658718546 9663676416 :=
  path (face J) hinv route922 (by decide +kernel)

/-- n = 4912127 (mod 8388608): B = 5658770386 (mod 9663676416), clock 30, endpoint 226862273 + 387420489 z. -/
def route923 : Chain :=
  ⟨⟨5658770386, 9663676416⟩, 30, [], 30⟩

theorem line923 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5658770386 9663676416 :=
  path (face J) hinv route923 (by decide +kernel)

/-- n = 4912264 (mod 8388608): B = 5658928210 (mod 9663676416), clock 30, endpoint 226868600 + 387420489 z. -/
def route924 : Chain :=
  ⟨⟨5658928210, 9663676416⟩, 30, [], 30⟩

theorem line924 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5658928210 9663676416 :=
  path (face J) hinv route924 (by decide +kernel)

/-- n = 4912340 (mod 8388608): B = 5659015762 (mod 9663676416), clock 30, endpoint 226872110 + 387420489 z. -/
def route925 : Chain :=
  ⟨⟨5659015762, 9663676416⟩, 30, [], 30⟩

theorem line925 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5659015762 9663676416 :=
  path (face J) hinv route925 (by decide +kernel)

/-- n = 4912475 (mod 8388608): B = 5659171282 (mod 9663676416), clock 30, endpoint 226878347 + 387420489 z. -/
def route926 : Chain :=
  ⟨⟨5659171282, 9663676416⟩, 30, [], 30⟩

theorem line926 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5659171282 9663676416 :=
  path (face J) hinv route926 (by decide +kernel)

/-- n = 4912766 (mod 8388608): B = 5659506514 (mod 9663676416), clock 30, endpoint 2042026058 + 3486784401 z. -/
def route927 : Chain :=
  ⟨⟨5659506514, 9663676416⟩, 30, [], 30⟩

theorem line927 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5659506514 9663676416 :=
  path (face J) hinv route927 (by decide +kernel)

/-- n = 4912767 (mod 8388608): B = 5659507666 (mod 9663676416), clock 30, endpoint 75630611 + 129140163 z. -/
def route928 : Chain :=
  ⟨⟨5659507666, 9663676416⟩, 30, [], 30⟩

theorem line928 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5659507666 9663676416 :=
  path (face J) hinv route928 (by decide +kernel)

/-- n = 4913290 (mod 8388608): B = 5660110162 (mod 9663676416), clock 30, endpoint 226915985 + 387420489 z. -/
def route929 : Chain :=
  ⟨⟨5660110162, 9663676416⟩, 30, [], 30⟩

theorem line929 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5660110162 9663676416 :=
  path (face J) hinv route929 (by decide +kernel)

/-- n = 4913374 (mod 8388608): B = 5660206930 (mod 9663676416), clock 30, endpoint 2042278778 + 3486784401 z. -/
def route930 : Chain :=
  ⟨⟨5660206930, 9663676416⟩, 30, [], 30⟩

theorem line930 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5660206930 9663676416 :=
  path (face J) hinv route930 (by decide +kernel)

/-- n = 4915033 (mod 8388608): B = 5662118098 (mod 9663676416), clock 30, endpoint 75665495 + 129140163 z. -/
def route931 : Chain :=
  ⟨⟨5662118098, 9663676416⟩, 30, [], 30⟩

theorem line931 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5662118098 9663676416 :=
  path (face J) hinv route931 (by decide +kernel)

/-- n = 4915038 (mod 8388608): B = 5662123858 (mod 9663676416), clock 30, endpoint 226996715 + 387420489 z. -/
def route932 : Chain :=
  ⟨⟨5662123858, 9663676416⟩, 30, [], 30⟩

theorem line932 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5662123858 9663676416 :=
  path (face J) hinv route932 (by decide +kernel)

/-- n = 4915233 (mod 8388608): B = 5662348498 (mod 9663676416), clock 30, endpoint 227005721 + 387420489 z. -/
def route933 : Chain :=
  ⟨⟨5662348498, 9663676416⟩, 30, [], 30⟩

theorem line933 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5662348498 9663676416 :=
  path (face J) hinv route933 (by decide +kernel)

/-- n = 4915589 (mod 8388608): B = 5662758610 (mod 9663676416), clock 30, endpoint 681066488 + 1162261467 z. -/
def route934 : Chain :=
  ⟨⟨5662758610, 9663676416⟩, 30, [], 30⟩

theorem line934 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5662758610 9663676416 :=
  path (face J) hinv route934 (by decide +kernel)

/-- n = 4916087 (mod 8388608): B = 5663332306 (mod 9663676416), clock 30, endpoint 75681722 + 129140163 z. -/
def route935 : Chain :=
  ⟨⟨5663332306, 9663676416⟩, 30, [], 30⟩

theorem line935 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5663332306 9663676416 :=
  path (face J) hinv route935 (by decide +kernel)

/-- n = 4916451 (mod 8388608): B = 5663751634 (mod 9663676416), clock 30, endpoint 227061974 + 387420489 z. -/
def route936 : Chain :=
  ⟨⟨5663751634, 9663676416⟩, 30, [], 30⟩

theorem line936 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5663751634 9663676416 :=
  path (face J) hinv route936 (by decide +kernel)

/-- n = 4916615 (mod 8388608): B = 5663940562 (mod 9663676416), clock 30, endpoint 681208643 + 1162261467 z. -/
def route937 : Chain :=
  ⟨⟨5663940562, 9663676416⟩, 30, [], 30⟩

theorem line937 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5663940562 9663676416 :=
  path (face J) hinv route937 (by decide +kernel)

/-- n = 4917075 (mod 8388608): B = 5664470482 (mod 9663676416), clock 30, endpoint 227090792 + 387420489 z. -/
def route938 : Chain :=
  ⟨⟨5664470482, 9663676416⟩, 30, [], 30⟩

theorem line938 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5664470482 9663676416 :=
  path (face J) hinv route938 (by decide +kernel)

/-- n = 4917305 (mod 8388608): B = 5664735442 (mod 9663676416), clock 30, endpoint 25233491 + 43046721 z. -/
def route939 : Chain :=
  ⟨⟨5664735442, 9663676416⟩, 30, [], 30⟩

theorem line939 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5664735442 9663676416 :=
  path (face J) hinv route939 (by decide +kernel)

/-- n = 4917349 (mod 8388608): B = 5664786130 (mod 9663676416), clock 30, endpoint 2043931016 + 3486784401 z. -/
def route940 : Chain :=
  ⟨⟨5664786130, 9663676416⟩, 30, [], 30⟩

theorem line940 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5664786130 9663676416 :=
  path (face J) hinv route940 (by decide +kernel)

/-- n = 4917363 (mod 8388608): B = 5664802258 (mod 9663676416), clock 30, endpoint 227104094 + 387420489 z. -/
def route941 : Chain :=
  ⟨⟨5664802258, 9663676416⟩, 30, [], 30⟩

theorem line941 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5664802258 9663676416 :=
  path (face J) hinv route941 (by decide +kernel)

/-- n = 4917726 (mod 8388608): B = 5665220434 (mod 9663676416), clock 30, endpoint 227120861 + 387420489 z. -/
def route942 : Chain :=
  ⟨⟨5665220434, 9663676416⟩, 30, [], 30⟩

theorem line942 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5665220434 9663676416 :=
  path (face J) hinv route942 (by decide +kernel)

/-- n = 4917807 (mod 8388608): B = 5665313746 (mod 9663676416), clock 30, endpoint 75708200 + 129140163 z. -/
def route943 : Chain :=
  ⟨⟨5665313746, 9663676416⟩, 30, [], 30⟩

theorem line943 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5665313746 9663676416 :=
  path (face J) hinv route943 (by decide +kernel)

/-- n = 4918014 (mod 8388608): B = 5665552210 (mod 9663676416), clock 30, endpoint 681402476 + 1162261467 z. -/
def route944 : Chain :=
  ⟨⟨5665552210, 9663676416⟩, 30, [], 30⟩

theorem line944 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5665552210 9663676416 :=
  path (face J) hinv route944 (by decide +kernel)

/-- n = 4918035 (mod 8388608): B = 5665576402 (mod 9663676416), clock 30, endpoint 75711710 + 129140163 z. -/
def route945 : Chain :=
  ⟨⟨5665576402, 9663676416⟩, 30, [], 30⟩

theorem line945 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5665576402 9663676416 :=
  path (face J) hinv route945 (by decide +kernel)

/-- n = 4918090 (mod 8388608): B = 5665639762 (mod 9663676416), clock 30, endpoint 681413006 + 1162261467 z. -/
def route946 : Chain :=
  ⟨⟨5665639762, 9663676416⟩, 30, [], 30⟩

theorem line946 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5665639762 9663676416 :=
  path (face J) hinv route946 (by decide +kernel)

/-- n = 4918279 (mod 8388608): B = 5665857490 (mod 9663676416), clock 30, endpoint 2044317575 + 3486784401 z. -/
def route947 : Chain :=
  ⟨⟨5665857490, 9663676416⟩, 30, [], 30⟩

theorem line947 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5665857490 9663676416 :=
  path (face J) hinv route947 (by decide +kernel)

/-- n = 4918390 (mod 8388608): B = 5665985362 (mod 9663676416), clock 30, endpoint 227151524 + 387420489 z. -/
def route948 : Chain :=
  ⟨⟨5665985362, 9663676416⟩, 30, [], 30⟩

theorem line948 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5665985362 9663676416 :=
  path (face J) hinv route948 (by decide +kernel)

/-- n = 4918426 (mod 8388608): B = 5666026834 (mod 9663676416), clock 30, endpoint 2044378676 + 3486784401 z. -/
def route949 : Chain :=
  ⟨⟨5666026834, 9663676416⟩, 30, [], 30⟩

theorem line949 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5666026834 9663676416 :=
  path (face J) hinv route949 (by decide +kernel)

/-- n = 4918504 (mod 8388608): B = 5666116690 (mod 9663676416), clock 30, endpoint 227156789 + 387420489 z. -/
def route950 : Chain :=
  ⟨⟨5666116690, 9663676416⟩, 30, [], 30⟩

theorem line950 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5666116690 9663676416 :=
  path (face J) hinv route950 (by decide +kernel)

/-- n = 4918520 (mod 8388608): B = 5666135122 (mod 9663676416), clock 30, endpoint 681472583 + 1162261467 z. -/
def route951 : Chain :=
  ⟨⟨5666135122, 9663676416⟩, 30, [], 30⟩

theorem line951 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5666135122 9663676416 :=
  path (face J) hinv route951 (by decide +kernel)

/-- n = 4918584 (mod 8388608): B = 5666208850 (mod 9663676416), clock 30, endpoint 681481451 + 1162261467 z. -/
def route952 : Chain :=
  ⟨⟨5666208850, 9663676416⟩, 30, [], 30⟩

theorem line952 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5666208850 9663676416 :=
  path (face J) hinv route952 (by decide +kernel)

/-- n = 4918678 (mod 8388608): B = 5666317138 (mod 9663676416), clock 30, endpoint 681494474 + 1162261467 z. -/
def route953 : Chain :=
  ⟨⟨5666317138, 9663676416⟩, 30, [], 30⟩

theorem line953 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5666317138 9663676416 :=
  path (face J) hinv route953 (by decide +kernel)

/-- n = 4918719 (mod 8388608): B = 5666364370 (mod 9663676416), clock 30, endpoint 75722240 + 129140163 z. -/
def route954 : Chain :=
  ⟨⟨5666364370, 9663676416⟩, 30, [], 30⟩

theorem line954 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5666364370 9663676416 :=
  path (face J) hinv route954 (by decide +kernel)

/-- n = 4918770 (mod 8388608): B = 5666423122 (mod 9663676416), clock 30, endpoint 227169074 + 387420489 z. -/
def route955 : Chain :=
  ⟨⟨5666423122, 9663676416⟩, 30, [], 30⟩

theorem line955 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5666423122 9663676416 :=
  path (face J) hinv route955 (by decide +kernel)

/-- n = 4918882 (mod 8388608): B = 5666552146 (mod 9663676416), clock 30, endpoint 2044568216 + 3486784401 z. -/
def route956 : Chain :=
  ⟨⟨5666552146, 9663676416⟩, 30, [], 30⟩

theorem line956 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5666552146 9663676416 :=
  path (face J) hinv route956 (by decide +kernel)

/-- n = 4918888 (mod 8388608): B = 5666559058 (mod 9663676416), clock 30, endpoint 681523571 + 1162261467 z. -/
def route957 : Chain :=
  ⟨⟨5666559058, 9663676416⟩, 30, [], 30⟩

theorem line957 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5666559058 9663676416 :=
  path (face J) hinv route957 (by decide +kernel)

/-- n = 4918926 (mod 8388608): B = 5666602834 (mod 9663676416), clock 30, endpoint 681528836 + 1162261467 z. -/
def route958 : Chain :=
  ⟨⟨5666602834, 9663676416⟩, 30, [], 30⟩

theorem line958 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5666602834 9663676416 :=
  path (face J) hinv route958 (by decide +kernel)

/-- n = 4919086 (mod 8388608): B = 5666787154 (mod 9663676416), clock 30, endpoint 6133959029 + 10460353203 z. -/
def route959 : Chain :=
  ⟨⟨5666787154, 9663676416⟩, 30, [], 30⟩

theorem line959 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5666787154 9663676416 :=
  path (face J) hinv route959 (by decide +kernel)

/-- n = 4919123 (mod 8388608): B = 5666829778 (mod 9663676416), clock 30, endpoint 681556133 + 1162261467 z. -/
def route960 : Chain :=
  ⟨⟨5666829778, 9663676416⟩, 30, [], 30⟩

theorem line960 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5666829778 9663676416 :=
  path (face J) hinv route960 (by decide +kernel)

/-- n = 4919352 (mod 8388608): B = 5667093586 (mod 9663676416), clock 30, endpoint 6134290724 + 10460353203 z. -/
def route961 : Chain :=
  ⟨⟨5667093586, 9663676416⟩, 30, [], 30⟩

theorem line961 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5667093586 9663676416 :=
  path (face J) hinv route961 (by decide +kernel)

/-- n = 4919493 (mod 8388608): B = 5667256018 (mod 9663676416), clock 30, endpoint 75734156 + 129140163 z. -/
def route962 : Chain :=
  ⟨⟨5667256018, 9663676416⟩, 30, [], 30⟩

theorem line962 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5667256018 9663676416 :=
  path (face J) hinv route962 (by decide +kernel)

/-- n = 4919818 (mod 8388608): B = 5667630418 (mod 9663676416), clock 30, endpoint 681652424 + 1162261467 z. -/
def route963 : Chain :=
  ⟨⟨5667630418, 9663676416⟩, 30, [], 30⟩

theorem line963 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5667630418 9663676416 :=
  path (face J) hinv route963 (by decide +kernel)

/-- n = 4920279 (mod 8388608): B = 5668161490 (mod 9663676416), clock 30, endpoint 681716297 + 1162261467 z. -/
def route964 : Chain :=
  ⟨⟨5668161490, 9663676416⟩, 30, [], 30⟩

theorem line964 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5668161490 9663676416 :=
  path (face J) hinv route964 (by decide +kernel)

/-- n = 4920359 (mod 8388608): B = 5668253650 (mod 9663676416), clock 30, endpoint 2045182142 + 3486784401 z. -/
def route965 : Chain :=
  ⟨⟨5668253650, 9663676416⟩, 30, [], 30⟩

theorem line965 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5668253650 9663676416 :=
  path (face J) hinv route965 (by decide +kernel)

/-- n = 4920514 (mod 8388608): B = 5668432210 (mod 9663676416), clock 30, endpoint 681748856 + 1162261467 z. -/
def route966 : Chain :=
  ⟨⟨5668432210, 9663676416⟩, 30, [], 30⟩

theorem line966 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5668432210 9663676416 :=
  path (face J) hinv route966 (by decide +kernel)

/-- n = 4921342 (mod 8388608): B = 5669386066 (mod 9663676416), clock 30, endpoint 2045590733 + 3486784401 z. -/
def route967 : Chain :=
  ⟨⟨5669386066, 9663676416⟩, 30, [], 30⟩

theorem line967 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5669386066 9663676416 :=
  path (face J) hinv route967 (by decide +kernel)

/-- n = 4921396 (mod 8388608): B = 5669448274 (mod 9663676416), clock 30, endpoint 681871061 + 1162261467 z. -/
def route968 : Chain :=
  ⟨⟨5669448274, 9663676416⟩, 30, [], 30⟩

theorem line968 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5669448274 9663676416 :=
  path (face J) hinv route968 (by decide +kernel)

/-- n = 4921517 (mod 8388608): B = 5669587666 (mod 9663676416), clock 30, endpoint 681887828 + 1162261467 z. -/
def route969 : Chain :=
  ⟨⟨5669587666, 9663676416⟩, 30, [], 30⟩

theorem line969 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5669587666 9663676416 :=
  path (face J) hinv route969 (by decide +kernel)

/-- n = 4921523 (mod 8388608): B = 5669594578 (mod 9663676416), clock 30, endpoint 681888656 + 1162261467 z. -/
def route970 : Chain :=
  ⟨⟨5669594578, 9663676416⟩, 30, [], 30⟩

theorem line970 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5669594578 9663676416 :=
  path (face J) hinv route970 (by decide +kernel)

/-- n = 4921797 (mod 8388608): B = 5669910226 (mod 9663676416), clock 30, endpoint 75769625 + 129140163 z. -/
def route971 : Chain :=
  ⟨⟨5669910226, 9663676416⟩, 30, [], 30⟩

theorem line971 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5669910226 9663676416 :=
  path (face J) hinv route971 (by decide +kernel)

/-- n = 4922472 (mod 8388608): B = 5670687826 (mod 9663676416), clock 30, endpoint 18414543827 + 31381059609 z. -/
def route972 : Chain :=
  ⟨⟨5670687826, 9663676416⟩, 30, [], 30⟩

theorem line972 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5670687826 9663676416 :=
  path (face J) hinv route972 (by decide +kernel)

/-- n = 4922942 (mod 8388608): B = 5671229266 (mod 9663676416), clock 30, endpoint 227361755 + 387420489 z. -/
def route973 : Chain :=
  ⟨⟨5671229266, 9663676416⟩, 30, [], 30⟩

theorem line973 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5671229266 9663676416 :=
  path (face J) hinv route973 (by decide +kernel)

/-- n = 4923120 (mod 8388608): B = 5671434322 (mod 9663676416), clock 30, endpoint 75789992 + 129140163 z. -/
def route974 : Chain :=
  ⟨⟨5671434322, 9663676416⟩, 30, [], 30⟩

theorem line974 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5671434322 9663676416 :=
  path (face J) hinv route974 (by decide +kernel)

/-- n = 4923441 (mod 8388608): B = 5671804114 (mod 9663676416), clock 30, endpoint 6139389593 + 10460353203 z. -/
def route975 : Chain :=
  ⟨⟨5671804114, 9663676416⟩, 30, [], 30⟩

theorem line975 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5671804114 9663676416 :=
  path (face J) hinv route975 (by decide +kernel)

/-- n = 4924030 (mod 8388608): B = 5672482642 (mod 9663676416), clock 30, endpoint 2046708020 + 3486784401 z. -/
def route976 : Chain :=
  ⟨⟨5672482642, 9663676416⟩, 30, [], 30⟩

theorem line976 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5672482642 9663676416 :=
  path (face J) hinv route976 (by decide +kernel)

/-- n = 4924136 (mod 8388608): B = 5672604754 (mod 9663676416), clock 30, endpoint 227416898 + 387420489 z. -/
def route977 : Chain :=
  ⟨⟨5672604754, 9663676416⟩, 30, [], 30⟩

theorem line977 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5672604754 9663676416 :=
  path (face J) hinv route977 (by decide +kernel)

/-- n = 4926255 (mod 8388608): B = 5675045842 (mod 9663676416), clock 30, endpoint 227514764 + 387420489 z. -/
def route978 : Chain :=
  ⟨⟨5675045842, 9663676416⟩, 30, [], 30⟩

theorem line978 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5675045842 9663676416 :=
  path (face J) hinv route978 (by decide +kernel)

/-- n = 4926639 (mod 8388608): B = 5675488210 (mod 9663676416), clock 30, endpoint 25281389 + 43046721 z. -/
def route979 : Chain :=
  ⟨⟨5675488210, 9663676416⟩, 30, [], 30⟩

theorem line979 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5675488210 9663676416 :=
  path (face J) hinv route979 (by decide +kernel)

/-- n = 4926879 (mod 8388608): B = 5675764690 (mod 9663676416), clock 30, endpoint 682630742 + 1162261467 z. -/
def route980 : Chain :=
  ⟨⟨5675764690, 9663676416⟩, 30, [], 30⟩

theorem line980 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5675764690 9663676416 :=
  path (face J) hinv route980 (by decide +kernel)

/-- n = 4927231 (mod 8388608): B = 5676170194 (mod 9663676416), clock 30, endpoint 75853280 + 129140163 z. -/
def route981 : Chain :=
  ⟨⟨5676170194, 9663676416⟩, 30, [], 30⟩

theorem line981 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5676170194 9663676416 :=
  path (face J) hinv route981 (by decide +kernel)

/-- n = 4927416 (mod 8388608): B = 5676383314 (mod 9663676416), clock 30, endpoint 682705145 + 1162261467 z. -/
def route982 : Chain :=
  ⟨⟨5676383314, 9663676416⟩, 30, [], 30⟩

theorem line982 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5676383314 9663676416 :=
  path (face J) hinv route982 (by decide +kernel)

/-- n = 4927465 (mod 8388608): B = 5676439762 (mod 9663676416), clock 30, endpoint 227570645 + 387420489 z. -/
def route983 : Chain :=
  ⟨⟨5676439762, 9663676416⟩, 30, [], 30⟩

theorem line983 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5676439762 9663676416 :=
  path (face J) hinv route983 (by decide +kernel)

/-- n = 4927720 (mod 8388608): B = 5676733522 (mod 9663676416), clock 30, endpoint 682747265 + 1162261467 z. -/
def route984 : Chain :=
  ⟨⟨5676733522, 9663676416⟩, 30, [], 30⟩

theorem line984 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5676733522 9663676416 :=
  path (face J) hinv route984 (by decide +kernel)

/-- n = 4928035 (mod 8388608): B = 5677096402 (mod 9663676416), clock 30, endpoint 227596970 + 387420489 z. -/
def route985 : Chain :=
  ⟨⟨5677096402, 9663676416⟩, 30, [], 30⟩

theorem line985 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5677096402 9663676416 :=
  path (face J) hinv route985 (by decide +kernel)

/-- n = 4928039 (mod 8388608): B = 5677101010 (mod 9663676416), clock 30, endpoint 682791464 + 1162261467 z. -/
def route986 : Chain :=
  ⟨⟨5677101010, 9663676416⟩, 30, [], 30⟩

theorem line986 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5677101010 9663676416 :=
  path (face J) hinv route986 (by decide +kernel)

/-- n = 4928115 (mod 8388608): B = 5677188562 (mod 9663676416), clock 30, endpoint 682801994 + 1162261467 z. -/
def route987 : Chain :=
  ⟨⟨5677188562, 9663676416⟩, 30, [], 30⟩

theorem line987 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5677188562 9663676416 :=
  path (face J) hinv route987 (by decide +kernel)

/-- n = 4928263 (mod 8388608): B = 5677359058 (mod 9663676416), clock 30, endpoint 227607500 + 387420489 z. -/
def route988 : Chain :=
  ⟨⟨5677359058, 9663676416⟩, 30, [], 30⟩

theorem line988 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5677359058 9663676416 :=
  path (face J) hinv route988 (by decide +kernel)

/-- n = 4928552 (mod 8388608): B = 5677691986 (mod 9663676416), clock 30, endpoint 227620847 + 387420489 z. -/
def route989 : Chain :=
  ⟨⟨5677691986, 9663676416⟩, 30, [], 30⟩

theorem line989 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5677691986 9663676416 :=
  path (face J) hinv route989 (by decide +kernel)

/-- n = 4928827 (mod 8388608): B = 5678008786 (mod 9663676416), clock 30, endpoint 75877850 + 129140163 z. -/
def route990 : Chain :=
  ⟨⟨5678008786, 9663676416⟩, 30, [], 30⟩

theorem line990 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5678008786 9663676416 :=
  path (face J) hinv route990 (by decide +kernel)

/-- n = 4928947 (mod 8388608): B = 5678147026 (mod 9663676416), clock 30, endpoint 227639090 + 387420489 z. -/
def route991 : Chain :=
  ⟨⟨5678147026, 9663676416⟩, 30, [], 30⟩

theorem line991 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5678147026 9663676416 :=
  path (face J) hinv route991 (by decide +kernel)

/-- n = 4929175 (mod 8388608): B = 5678409682 (mod 9663676416), clock 30, endpoint 227649620 + 387420489 z. -/
def route992 : Chain :=
  ⟨⟨5678409682, 9663676416⟩, 30, [], 30⟩

theorem line992 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5678409682 9663676416 :=
  path (face J) hinv route992 (by decide +kernel)

/-- n = 4930616 (mod 8388608): B = 5680069714 (mod 9663676416), clock 30, endpoint 6148336610 + 10460353203 z. -/
def route993 : Chain :=
  ⟨⟨5680069714, 9663676416⟩, 30, [], 30⟩

theorem line993 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5680069714 9663676416 :=
  path (face J) hinv route993 (by decide +kernel)

/-- n = 4930707 (mod 8388608): B = 5680174546 (mod 9663676416), clock 30, endpoint 683161121 + 1162261467 z. -/
def route994 : Chain :=
  ⟨⟨5680174546, 9663676416⟩, 30, [], 30⟩

theorem line994 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5680174546 9663676416 :=
  path (face J) hinv route994 (by decide +kernel)

/-- n = 4931763 (mod 8388608): B = 5681391058 (mod 9663676416), clock 30, endpoint 683307434 + 1162261467 z. -/
def route995 : Chain :=
  ⟨⟨5681391058, 9663676416⟩, 30, [], 30⟩

theorem line995 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5681391058 9663676416 :=
  path (face J) hinv route995 (by decide +kernel)

/-- n = 4931951 (mod 8388608): B = 5681607634 (mod 9663676416), clock 30, endpoint 683333480 + 1162261467 z. -/
def route996 : Chain :=
  ⟨⟨5681607634, 9663676416⟩, 30, [], 30⟩

theorem line996 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5681607634 9663676416 :=
  path (face J) hinv route996 (by decide +kernel)

/-- n = 4932005 (mod 8388608): B = 5681669842 (mod 9663676416), clock 30, endpoint 75926774 + 129140163 z. -/
def route997 : Chain :=
  ⟨⟨5681669842, 9663676416⟩, 30, [], 30⟩

theorem line997 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5681669842 9663676416 :=
  path (face J) hinv route997 (by decide +kernel)

/-- n = 4932841 (mod 8388608): B = 5682632914 (mod 9663676416), clock 30, endpoint 75939644 + 129140163 z. -/
def route998 : Chain :=
  ⟨⟨5682632914, 9663676416⟩, 30, [], 30⟩

theorem line998 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5682632914 9663676416 :=
  path (face J) hinv route998 (by decide +kernel)

/-- n = 4932846 (mod 8388608): B = 5682638674 (mod 9663676416), clock 30, endpoint 227819162 + 387420489 z. -/
def route999 : Chain :=
  ⟨⟨5682638674, 9663676416⟩, 30, [], 30⟩

theorem line999 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5682638674 9663676416 :=
  path (face J) hinv route999 (by decide +kernel)

/-- n = 4933031 (mod 8388608): B = 5682851794 (mod 9663676416), clock 30, endpoint 75942569 + 129140163 z. -/
def route1000 : Chain :=
  ⟨⟨5682851794, 9663676416⟩, 30, [], 30⟩

theorem line1000 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5682851794 9663676416 :=
  path (face J) hinv route1000 (by decide +kernel)

/-- n = 4933652 (mod 8388608): B = 5683567186 (mod 9663676416), clock 30, endpoint 227856386 + 387420489 z. -/
def route1001 : Chain :=
  ⟨⟨5683567186, 9663676416⟩, 30, [], 30⟩

theorem line1001 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5683567186 9663676416 :=
  path (face J) hinv route1001 (by decide +kernel)

/-- n = 4933879 (mod 8388608): B = 5683828690 (mod 9663676416), clock 30, endpoint 227866871 + 387420489 z. -/
def route1002 : Chain :=
  ⟨⟨5683828690, 9663676416⟩, 30, [], 30⟩

theorem line1002 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5683828690 9663676416 :=
  path (face J) hinv route1002 (by decide +kernel)

/-- n = 4934374 (mod 8388608): B = 5684398930 (mod 9663676416), clock 30, endpoint 227889731 + 387420489 z. -/
def route1003 : Chain :=
  ⟨⟨5684398930, 9663676416⟩, 30, [], 30⟩

theorem line1003 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5684398930 9663676416 :=
  path (face J) hinv route1003 (by decide +kernel)

/-- n = 4934548 (mod 8388608): B = 5684599378 (mod 9663676416), clock 30, endpoint 683693300 + 1162261467 z. -/
def route1004 : Chain :=
  ⟨⟨5684599378, 9663676416⟩, 30, [], 30⟩

theorem line1004 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5684599378 9663676416 :=
  path (face J) hinv route1004 (by decide +kernel)

/-- n = 4934602 (mod 8388608): B = 5684661586 (mod 9663676416), clock 30, endpoint 227900261 + 387420489 z. -/
def route1005 : Chain :=
  ⟨⟨5684661586, 9663676416⟩, 30, [], 30⟩

theorem line1005 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5684661586 9663676416 :=
  path (face J) hinv route1005 (by decide +kernel)

/-- n = 4934966 (mod 8388608): B = 5685080914 (mod 9663676416), clock 30, endpoint 683751215 + 1162261467 z. -/
def route1006 : Chain :=
  ⟨⟨5685080914, 9663676416⟩, 30, [], 30⟩

theorem line1006 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5685080914 9663676416 :=
  path (face J) hinv route1006 (by decide +kernel)

/-- n = 4935069 (mod 8388608): B = 5685199570 (mod 9663676416), clock 30, endpoint 683765489 + 1162261467 z. -/
def route1007 : Chain :=
  ⟨⟨5685199570, 9663676416⟩, 30, [], 30⟩

theorem line1007 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5685199570 9663676416 :=
  path (face J) hinv route1007 (by decide +kernel)

/-- n = 4935422 (mod 8388608): B = 5685606226 (mod 9663676416), clock 30, endpoint 683814395 + 1162261467 z. -/
def route1008 : Chain :=
  ⟨⟨5685606226, 9663676416⟩, 30, [], 30⟩

theorem line1008 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5685606226 9663676416 :=
  path (face J) hinv route1008 (by decide +kernel)

/-- n = 4935666 (mod 8388608): B = 5685887314 (mod 9663676416), clock 30, endpoint 227949401 + 387420489 z. -/
def route1009 : Chain :=
  ⟨⟨5685887314, 9663676416⟩, 30, [], 30⟩

theorem line1009 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5685887314 9663676416 :=
  path (face J) hinv route1009 (by decide +kernel)

/-- n = 4935780 (mod 8388608): B = 5686018642 (mod 9663676416), clock 30, endpoint 227954666 + 387420489 z. -/
def route1010 : Chain :=
  ⟨⟨5686018642, 9663676416⟩, 30, [], 30⟩

theorem line1010 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5686018642 9663676416 :=
  path (face J) hinv route1010 (by decide +kernel)

/-- n = 4935921 (mod 8388608): B = 5686181074 (mod 9663676416), clock 30, endpoint 683883533 + 1162261467 z. -/
def route1011 : Chain :=
  ⟨⟨5686181074, 9663676416⟩, 30, [], 30⟩

theorem line1011 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5686181074 9663676416 :=
  path (face J) hinv route1011 (by decide +kernel)

/-- n = 4936312 (mod 8388608): B = 5686631506 (mod 9663676416), clock 30, endpoint 227979236 + 387420489 z. -/
def route1012 : Chain :=
  ⟨⟨5686631506, 9663676416⟩, 30, [], 30⟩

theorem line1012 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5686631506 9663676416 :=
  path (face J) hinv route1012 (by decide +kernel)

/-- n = 4936494 (mod 8388608): B = 5686841170 (mod 9663676416), clock 30, endpoint 2051888768 + 3486784401 z. -/
def route1013 : Chain :=
  ⟨⟨5686841170, 9663676416⟩, 30, [], 30⟩

theorem line1013 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5686841170 9663676416 :=
  path (face J) hinv route1013 (by decide +kernel)

/-- n = 4937007 (mod 8388608): B = 5687432146 (mod 9663676416), clock 30, endpoint 684034004 + 1162261467 z. -/
def route1014 : Chain :=
  ⟨⟨5687432146, 9663676416⟩, 30, [], 30⟩

theorem line1014 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5687432146 9663676416 :=
  path (face J) hinv route1014 (by decide +kernel)

/-- n = 4937598 (mod 8388608): B = 5688112978 (mod 9663676416), clock 30, endpoint 76012877 + 129140163 z. -/
def route1015 : Chain :=
  ⟨⟨5688112978, 9663676416⟩, 30, [], 30⟩

theorem line1015 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5688112978 9663676416 :=
  path (face J) hinv route1015 (by decide +kernel)

/-- n = 4937743 (mod 8388608): B = 5688280018 (mod 9663676416), clock 30, endpoint 76015109 + 129140163 z. -/
def route1016 : Chain :=
  ⟨⟨5688280018, 9663676416⟩, 30, [], 30⟩

theorem line1016 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5688280018 9663676416 :=
  path (face J) hinv route1016 (by decide +kernel)

/-- n = 4938290 (mod 8388608): B = 5688910162 (mod 9663676416), clock 30, endpoint 684211763 + 1162261467 z. -/
def route1017 : Chain :=
  ⟨⟨5688910162, 9663676416⟩, 30, [], 30⟩

theorem line1017 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5688910162 9663676416 :=
  path (face J) hinv route1017 (by decide +kernel)

/-- n = 4938784 (mod 8388608): B = 5689479250 (mod 9663676416), clock 30, endpoint 684280208 + 1162261467 z. -/
def route1018 : Chain :=
  ⟨⟨5689479250, 9663676416⟩, 30, [], 30⟩

theorem line1018 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5689479250 9663676416 :=
  path (face J) hinv route1018 (by decide +kernel)

/-- n = 4938842 (mod 8388608): B = 5689546066 (mod 9663676416), clock 30, endpoint 2052864731 + 3486784401 z. -/
def route1019 : Chain :=
  ⟨⟨5689546066, 9663676416⟩, 30, [], 30⟩

theorem line1019 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5689546066 9663676416 :=
  path (face J) hinv route1019 (by decide +kernel)

/-- n = 4938870 (mod 8388608): B = 5689578322 (mod 9663676416), clock 30, endpoint 684292124 + 1162261467 z. -/
def route1020 : Chain :=
  ⟨⟨5689578322, 9663676416⟩, 30, [], 30⟩

theorem line1020 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5689578322 9663676416 :=
  path (face J) hinv route1020 (by decide +kernel)

/-- n = 4938942 (mod 8388608): B = 5689661266 (mod 9663676416), clock 30, endpoint 228100700 + 387420489 z. -/
def route1021 : Chain :=
  ⟨⟨5689661266, 9663676416⟩, 30, [], 30⟩

theorem line1021 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5689661266 9663676416 :=
  path (face J) hinv route1021 (by decide +kernel)

/-- n = 4939007 (mod 8388608): B = 5689736146 (mod 9663676416), clock 30, endpoint 6158799947 + 10460353203 z. -/
def route1022 : Chain :=
  ⟨⟨5689736146, 9663676416⟩, 30, [], 30⟩

theorem line1022 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5689736146 9663676416 :=
  path (face J) hinv route1022 (by decide +kernel)

/-- n = 4940118 (mod 8388608): B = 5691016018 (mod 9663676416), clock 30, endpoint 2053395110 + 3486784401 z. -/
def route1023 : Chain :=
  ⟨⟨5691016018, 9663676416⟩, 30, [], 30⟩

theorem line1023 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5691016018 9663676416 :=
  path (face J) hinv route1023 (by decide +kernel)

/-- n = 4940244 (mod 8388608): B = 5691161170 (mod 9663676416), clock 30, endpoint 76053611 + 129140163 z. -/
def route1024 : Chain :=
  ⟨⟨5691161170, 9663676416⟩, 30, [], 30⟩

theorem line1024 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5691161170 9663676416 :=
  path (face J) hinv route1024 (by decide +kernel)

/-- n = 4941042 (mod 8388608): B = 5692080466 (mod 9663676416), clock 30, endpoint 76065896 + 129140163 z. -/
def route1025 : Chain :=
  ⟨⟨5692080466, 9663676416⟩, 30, [], 30⟩

theorem line1025 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5692080466 9663676416 :=
  path (face J) hinv route1025 (by decide +kernel)

/-- n = 4941553 (mod 8388608): B = 5692669138 (mod 9663676416), clock 30, endpoint 6161974742 + 10460353203 z. -/
def route1026 : Chain :=
  ⟨⟨5692669138, 9663676416⟩, 30, [], 30⟩

theorem line1026 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5692669138 9663676416 :=
  path (face J) hinv route1026 (by decide +kernel)

/-- n = 4941559 (mod 8388608): B = 5692676050 (mod 9663676416), clock 30, endpoint 25357952 + 43046721 z. -/
def route1027 : Chain :=
  ⟨⟨5692676050, 9663676416⟩, 30, [], 30⟩

theorem line1027 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5692676050 9663676416 :=
  path (face J) hinv route1027 (by decide +kernel)

/-- n = 4941923 (mod 8388608): B = 5693095378 (mod 9663676416), clock 30, endpoint 76079459 + 129140163 z. -/
def route1028 : Chain :=
  ⟨⟨5693095378, 9663676416⟩, 30, [], 30⟩

theorem line1028 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5693095378 9663676416 :=
  path (face J) hinv route1028 (by decide +kernel)

/-- n = 4942035 (mod 8388608): B = 5693224402 (mod 9663676416), clock 30, endpoint 228243548 + 387420489 z. -/
def route1029 : Chain :=
  ⟨⟨5693224402, 9663676416⟩, 30, [], 30⟩

theorem line1029 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5693224402 9663676416 :=
  path (face J) hinv route1029 (by decide +kernel)

/-- n = 4942097 (mod 8388608): B = 5693295826 (mod 9663676416), clock 30, endpoint 684739232 + 1162261467 z. -/
def route1030 : Chain :=
  ⟨⟨5693295826, 9663676416⟩, 30, [], 30⟩

theorem line1030 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5693295826 9663676416 :=
  path (face J) hinv route1030 (by decide +kernel)

/-- n = 4942161 (mod 8388608): B = 5693369554 (mod 9663676416), clock 30, endpoint 684748100 + 1162261467 z. -/
def route1031 : Chain :=
  ⟨⟨5693369554, 9663676416⟩, 30, [], 30⟩

theorem line1031 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5693369554 9663676416 :=
  path (face J) hinv route1031 (by decide +kernel)

/-- n = 4942687 (mod 8388608): B = 5693975506 (mod 9663676416), clock 30, endpoint 2054462933 + 3486784401 z. -/
def route1032 : Chain :=
  ⟨⟨5693975506, 9663676416⟩, 30, [], 30⟩

theorem line1032 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5693975506 9663676416 :=
  path (face J) hinv route1032 (by decide +kernel)

/-- n = 4943167 (mod 8388608): B = 5694528466 (mod 9663676416), clock 30, endpoint 684887483 + 1162261467 z. -/
def route1033 : Chain :=
  ⟨⟨5694528466, 9663676416⟩, 30, [], 30⟩

theorem line1033 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5694528466 9663676416 :=
  path (face J) hinv route1033 (by decide +kernel)

/-- n = 4943187 (mod 8388608): B = 5694551506 (mod 9663676416), clock 30, endpoint 684890255 + 1162261467 z. -/
def route1034 : Chain :=
  ⟨⟨5694551506, 9663676416⟩, 30, [], 30⟩

theorem line1034 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5694551506 9663676416 :=
  path (face J) hinv route1034 (by decide +kernel)

/-- n = 4943269 (mod 8388608): B = 5694645970 (mod 9663676416), clock 30, endpoint 25366727 + 43046721 z. -/
def route1035 : Chain :=
  ⟨⟨5694645970, 9663676416⟩, 30, [], 30⟩

theorem line1035 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5694645970 9663676416 :=
  path (face J) hinv route1035 (by decide +kernel)

/-- n = 4943286 (mod 8388608): B = 5694665554 (mod 9663676416), clock 30, endpoint 684903971 + 1162261467 z. -/
def route1036 : Chain :=
  ⟨⟨5694665554, 9663676416⟩, 30, [], 30⟩

theorem line1036 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5694665554 9663676416 :=
  path (face J) hinv route1036 (by decide +kernel)

/-- n = 4943291 (mod 8388608): B = 5694671314 (mod 9663676416), clock 30, endpoint 76100519 + 129140163 z. -/
def route1037 : Chain :=
  ⟨⟨5694671314, 9663676416⟩, 30, [], 30⟩

theorem line1037 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5694671314 9663676416 :=
  path (face J) hinv route1037 (by decide +kernel)

/-- n = 4943517 (mod 8388608): B = 5694931666 (mod 9663676416), clock 30, endpoint 228311993 + 387420489 z. -/
def route1038 : Chain :=
  ⟨⟨5694931666, 9663676416⟩, 30, [], 30⟩

theorem line1038 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5694931666 9663676416 :=
  path (face J) hinv route1038 (by decide +kernel)

/-- n = 4943611 (mod 8388608): B = 5695039954 (mod 9663676416), clock 30, endpoint 25368482 + 43046721 z. -/
def route1039 : Chain :=
  ⟨⟨5695039954, 9663676416⟩, 30, [], 30⟩

theorem line1039 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5695039954 9663676416 :=
  path (face J) hinv route1039 (by decide +kernel)

/-- n = 4944232 (mod 8388608): B = 5695755346 (mod 9663676416), clock 30, endpoint 228345014 + 387420489 z. -/
def route1040 : Chain :=
  ⟨⟨5695755346, 9663676416⟩, 30, [], 30⟩

theorem line1040 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5695755346 9663676416 :=
  path (face J) hinv route1040 (by decide +kernel)

/-- n = 4944312 (mod 8388608): B = 5695847506 (mod 9663676416), clock 30, endpoint 685046126 + 1162261467 z. -/
def route1041 : Chain :=
  ⟨⟨5695847506, 9663676416⟩, 30, [], 30⟩

theorem line1041 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5695847506 9663676416 :=
  path (face J) hinv route1041 (by decide +kernel)

/-- n = 4944536 (mod 8388608): B = 5696105554 (mod 9663676416), clock 30, endpoint 228359054 + 387420489 z. -/
def route1042 : Chain :=
  ⟨⟨5696105554, 9663676416⟩, 30, [], 30⟩

theorem line1042 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5696105554 9663676416 :=
  path (face J) hinv route1042 (by decide +kernel)

/-- n = 4944999 (mod 8388608): B = 5696638930 (mod 9663676416), clock 30, endpoint 228380438 + 387420489 z. -/
def route1043 : Chain :=
  ⟨⟨5696638930, 9663676416⟩, 30, [], 30⟩

theorem line1043 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5696638930 9663676416 :=
  path (face J) hinv route1043 (by decide +kernel)

/-- n = 4945038 (mod 8388608): B = 5696683858 (mod 9663676416), clock 30, endpoint 2055440144 + 3486784401 z. -/
def route1044 : Chain :=
  ⟨⟨5696683858, 9663676416⟩, 30, [], 30⟩

theorem line1044 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5696683858 9663676416 :=
  path (face J) hinv route1044 (by decide +kernel)

/-- n = 4945302 (mod 8388608): B = 5696987986 (mod 9663676416), clock 30, endpoint 685183292 + 1162261467 z. -/
def route1045 : Chain :=
  ⟨⟨5696987986, 9663676416⟩, 30, [], 30⟩

theorem line1045 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5696987986 9663676416 :=
  path (face J) hinv route1045 (by decide +kernel)

/-- n = 4945519 (mod 8388608): B = 5697237970 (mod 9663676416), clock 30, endpoint 76134818 + 129140163 z. -/
def route1046 : Chain :=
  ⟨⟨5697237970, 9663676416⟩, 30, [], 30⟩

theorem line1046 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5697237970 9663676416 :=
  path (face J) hinv route1046 (by decide +kernel)

/-- n = 4945663 (mod 8388608): B = 5697403858 (mod 9663676416), clock 30, endpoint 25379012 + 43046721 z. -/
def route1047 : Chain :=
  ⟨⟨5697403858, 9663676416⟩, 30, [], 30⟩

theorem line1047 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5697403858 9663676416 :=
  path (face J) hinv route1047 (by decide +kernel)

/-- n = 4945784 (mod 8388608): B = 5697543250 (mod 9663676416), clock 30, endpoint 685250075 + 1162261467 z. -/
def route1048 : Chain :=
  ⟨⟨5697543250, 9663676416⟩, 30, [], 30⟩

theorem line1048 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5697543250 9663676416 :=
  path (face J) hinv route1048 (by decide +kernel)

/-- n = 4946697 (mod 8388608): B = 5698595026 (mod 9663676416), clock 30, endpoint 76152953 + 129140163 z. -/
def route1049 : Chain :=
  ⟨⟨5698595026, 9663676416⟩, 30, [], 30⟩

theorem line1049 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5698595026 9663676416 :=
  path (face J) hinv route1049 (by decide +kernel)

/-- n = 4948115 (mod 8388608): B = 5700228562 (mod 9663676416), clock 30, endpoint 228524348 + 387420489 z. -/
def route1050 : Chain :=
  ⟨⟨5700228562, 9663676416⟩, 30, [], 30⟩

theorem line1050 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5700228562 9663676416 :=
  path (face J) hinv route1050 (by decide +kernel)

/-- n = 4948243 (mod 8388608): B = 5700376018 (mod 9663676416), clock 30, endpoint 228530261 + 387420489 z. -/
def route1051 : Chain :=
  ⟨⟨5700376018, 9663676416⟩, 30, [], 30⟩

theorem line1051 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5700376018 9663676416 :=
  path (face J) hinv route1051 (by decide +kernel)

/-- n = 4948314 (mod 8388608): B = 5700457810 (mod 9663676416), clock 30, endpoint 2056801835 + 3486784401 z. -/
def route1052 : Chain :=
  ⟨⟨5700457810, 9663676416⟩, 30, [], 30⟩

theorem line1052 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5700457810 9663676416 :=
  path (face J) hinv route1052 (by decide +kernel)

/-- n = 4948331 (mod 8388608): B = 5700477394 (mod 9663676416), clock 30, endpoint 76178108 + 129140163 z. -/
def route1053 : Chain :=
  ⟨⟨5700477394, 9663676416⟩, 30, [], 30⟩

theorem line1053 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5700477394 9663676416 :=
  path (face J) hinv route1053 (by decide +kernel)

/-- n = 4949219 (mod 8388608): B = 5701500370 (mod 9663676416), clock 30, endpoint 76191779 + 129140163 z. -/
def route1054 : Chain :=
  ⟨⟨5701500370, 9663676416⟩, 30, [], 30⟩

theorem line1054 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5701500370 9663676416 :=
  path (face J) hinv route1054 (by decide +kernel)

/-- n = 4949250 (mod 8388608): B = 5701536082 (mod 9663676416), clock 30, endpoint 685730297 + 1162261467 z. -/
def route1055 : Chain :=
  ⟨⟨5701536082, 9663676416⟩, 30, [], 30⟩

theorem line1055 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5701536082 9663676416 :=
  path (face J) hinv route1055 (by decide +kernel)

/-- n = 4949528 (mod 8388608): B = 5701856338 (mod 9663676416), clock 30, endpoint 6171919328 + 10460353203 z. -/
def route1056 : Chain :=
  ⟨⟨5701856338, 9663676416⟩, 30, [], 30⟩

theorem line1056 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5701856338 9663676416 :=
  path (face J) hinv route1056 (by decide +kernel)

/-- n = 4949568 (mod 8388608): B = 5701902418 (mod 9663676416), clock 30, endpoint 2057323070 + 3486784401 z. -/
def route1057 : Chain :=
  ⟨⟨5701902418, 9663676416⟩, 30, [], 30⟩

theorem line1057 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5701902418 9663676416 :=
  path (face J) hinv route1057 (by decide +kernel)

/-- n = 4949583 (mod 8388608): B = 5701919698 (mod 9663676416), clock 30, endpoint 2057329307 + 3486784401 z. -/
def route1058 : Chain :=
  ⟨⟨5701919698, 9663676416⟩, 30, [], 30⟩

theorem line1058 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5701919698 9663676416 :=
  path (face J) hinv route1058 (by decide +kernel)

/-- n = 4949761 (mod 8388608): B = 5702124754 (mod 9663676416), clock 30, endpoint 685801100 + 1162261467 z. -/
def route1059 : Chain :=
  ⟨⟨5702124754, 9663676416⟩, 30, [], 30⟩

theorem line1059 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5702124754 9663676416 :=
  path (face J) hinv route1059 (by decide +kernel)

/-- n = 4949842 (mod 8388608): B = 5702218066 (mod 9663676416), clock 30, endpoint 685812320 + 1162261467 z. -/
def route1060 : Chain :=
  ⟨⟨5702218066, 9663676416⟩, 30, [], 30⟩

theorem line1060 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5702218066 9663676416 :=
  path (face J) hinv route1060 (by decide +kernel)

/-- n = 4949902 (mod 8388608): B = 5702287186 (mod 9663676416), clock 30, endpoint 228606878 + 387420489 z. -/
def route1061 : Chain :=
  ⟨⟨5702287186, 9663676416⟩, 30, [], 30⟩

theorem line1061 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5702287186 9663676416 :=
  path (face J) hinv route1061 (by decide +kernel)

/-- n = 4950266 (mod 8388608): B = 5702706514 (mod 9663676416), clock 30, endpoint 685871066 + 1162261467 z. -/
def route1062 : Chain :=
  ⟨⟨5702706514, 9663676416⟩, 30, [], 30⟩

theorem line1062 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5702706514 9663676416 :=
  path (face J) hinv route1062 (by decide +kernel)

/-- n = 4950274 (mod 8388608): B = 5702715730 (mod 9663676416), clock 30, endpoint 228624059 + 387420489 z. -/
def route1063 : Chain :=
  ⟨⟨5702715730, 9663676416⟩, 30, [], 30⟩

theorem line1063 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5702715730 9663676416 :=
  path (face J) hinv route1063 (by decide +kernel)

/-- n = 4950318 (mod 8388608): B = 5702766418 (mod 9663676416), clock 30, endpoint 2057634812 + 3486784401 z. -/
def route1064 : Chain :=
  ⟨⟨5702766418, 9663676416⟩, 30, [], 30⟩

theorem line1064 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5702766418 9663676416 :=
  path (face J) hinv route1064 (by decide +kernel)

/-- n = 4951222 (mod 8388608): B = 5703807826 (mod 9663676416), clock 30, endpoint 228667841 + 387420489 z. -/
def route1065 : Chain :=
  ⟨⟨5703807826, 9663676416⟩, 30, [], 30⟩

theorem line1065 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5703807826 9663676416 :=
  path (face J) hinv route1065 (by decide +kernel)

/-- n = 4951498 (mod 8388608): B = 5704125778 (mod 9663676416), clock 30, endpoint 228680588 + 387420489 z. -/
def route1066 : Chain :=
  ⟨⟨5704125778, 9663676416⟩, 30, [], 30⟩

theorem line1066 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5704125778 9663676416 :=
  path (face J) hinv route1066 (by decide +kernel)

/-- n = 4951675 (mod 8388608): B = 5704329682 (mod 9663676416), clock 30, endpoint 76229588 + 129140163 z. -/
def route1067 : Chain :=
  ⟨⟨5704329682, 9663676416⟩, 30, [], 30⟩

theorem line1067 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5704329682 9663676416 :=
  path (face J) hinv route1067 (by decide +kernel)

/-- n = 4951941 (mod 8388608): B = 5704636114 (mod 9663676416), clock 30, endpoint 76233683 + 129140163 z. -/
def route1068 : Chain :=
  ⟨⟨5704636114, 9663676416⟩, 30, [], 30⟩

theorem line1068 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5704636114 9663676416 :=
  path (face J) hinv route1068 (by decide +kernel)

/-- n = 4952406 (mod 8388608): B = 5705171794 (mod 9663676416), clock 30, endpoint 686167568 + 1162261467 z. -/
def route1069 : Chain :=
  ⟨⟨5705171794, 9663676416⟩, 30, [], 30⟩

theorem line1069 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5705171794 9663676416 :=
  path (face J) hinv route1069 (by decide +kernel)

/-- n = 4952440 (mod 8388608): B = 5705210962 (mod 9663676416), clock 30, endpoint 228724094 + 387420489 z. -/
def route1070 : Chain :=
  ⟨⟨5705210962, 9663676416⟩, 30, [], 30⟩

theorem line1070 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5705210962 9663676416 :=
  path (face J) hinv route1070 (by decide +kernel)

/-- n = 4952627 (mod 8388608): B = 5705426386 (mod 9663676416), clock 30, endpoint 686198189 + 1162261467 z. -/
def route1071 : Chain :=
  ⟨⟨5705426386, 9663676416⟩, 30, [], 30⟩

theorem line1071 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5705426386 9663676416 :=
  path (face J) hinv route1071 (by decide +kernel)

/-- n = 4953128 (mod 8388608): B = 5706003538 (mod 9663676416), clock 30, endpoint 686267603 + 1162261467 z. -/
def route1072 : Chain :=
  ⟨⟨5706003538, 9663676416⟩, 30, [], 30⟩

theorem line1072 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5706003538 9663676416 :=
  path (face J) hinv route1072 (by decide +kernel)

/-- n = 4953573 (mod 8388608): B = 5706516178 (mod 9663676416), clock 30, endpoint 2058987782 + 3486784401 z. -/
def route1073 : Chain :=
  ⟨⟨5706516178, 9663676416⟩, 30, [], 30⟩

theorem line1073 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5706516178 9663676416 :=
  path (face J) hinv route1073 (by decide +kernel)

/-- n = 4953714 (mod 8388608): B = 5706678610 (mod 9663676416), clock 30, endpoint 686348795 + 1162261467 z. -/
def route1074 : Chain :=
  ⟨⟨5706678610, 9663676416⟩, 30, [], 30⟩

theorem line1074 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5706678610 9663676416 :=
  path (face J) hinv route1074 (by decide +kernel)

/-- n = 4955200 (mod 8388608): B = 5708390482 (mod 9663676416), clock 30, endpoint 2059664051 + 3486784401 z. -/
def route1075 : Chain :=
  ⟨⟨5708390482, 9663676416⟩, 30, [], 30⟩

theorem line1075 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5708390482 9663676416 :=
  path (face J) hinv route1075 (by decide +kernel)

/-- n = 4955579 (mod 8388608): B = 5708827090 (mod 9663676416), clock 30, endpoint 228869066 + 387420489 z. -/
def route1076 : Chain :=
  ⟨⟨5708827090, 9663676416⟩, 30, [], 30⟩

theorem line1076 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5708827090 9663676416 :=
  path (face J) hinv route1076 (by decide +kernel)

/-- n = 4955722 (mod 8388608): B = 5708991826 (mod 9663676416), clock 30, endpoint 2059881023 + 3486784401 z. -/
def route1077 : Chain :=
  ⟨⟨5708991826, 9663676416⟩, 30, [], 30⟩

theorem line1077 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5708991826 9663676416 :=
  path (face J) hinv route1077 (by decide +kernel)

/-- n = 4955970 (mod 8388608): B = 5709277522 (mod 9663676416), clock 30, endpoint 2059984106 + 3486784401 z. -/
def route1078 : Chain :=
  ⟨⟨5709277522, 9663676416⟩, 30, [], 30⟩

theorem line1078 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5709277522 9663676416 :=
  path (face J) hinv route1078 (by decide +kernel)

/-- n = 4956024 (mod 8388608): B = 5709339730 (mod 9663676416), clock 30, endpoint 686668853 + 1162261467 z. -/
def route1079 : Chain :=
  ⟨⟨5709339730, 9663676416⟩, 30, [], 30⟩

theorem line1079 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5709339730 9663676416 :=
  path (face J) hinv route1079 (by decide +kernel)

/-- n = 4956821 (mod 8388608): B = 5710257874 (mod 9663676416), clock 30, endpoint 25436270 + 43046721 z. -/
def route1080 : Chain :=
  ⟨⟨5710257874, 9663676416⟩, 30, [], 30⟩

theorem line1080 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5710257874 9663676416 :=
  path (face J) hinv route1080 (by decide +kernel)

/-- n = 4956830 (mod 8388608): B = 5710268242 (mod 9663676416), clock 30, endpoint 2060341571 + 3486784401 z. -/
def route1081 : Chain :=
  ⟨⟨5710268242, 9663676416⟩, 30, [], 30⟩

theorem line1081 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5710268242 9663676416 :=
  path (face J) hinv route1081 (by decide +kernel)

/-- n = 4957107 (mod 8388608): B = 5710587346 (mod 9663676416), clock 30, endpoint 228939635 + 387420489 z. -/
def route1082 : Chain :=
  ⟨⟨5710587346, 9663676416⟩, 30, [], 30⟩

theorem line1082 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5710587346 9663676416 :=
  path (face J) hinv route1082 (by decide +kernel)

/-- n = 4957183 (mod 8388608): B = 5710674898 (mod 9663676416), clock 30, endpoint 228943145 + 387420489 z. -/
def route1083 : Chain :=
  ⟨⟨5710674898, 9663676416⟩, 30, [], 30⟩

theorem line1083 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5710674898 9663676416 :=
  path (face J) hinv route1083 (by decide +kernel)

/-- n = 4958271 (mod 8388608): B = 5711928274 (mod 9663676416), clock 30, endpoint 686980178 + 1162261467 z. -/
def route1084 : Chain :=
  ⟨⟨5711928274, 9663676416⟩, 30, [], 30⟩

theorem line1084 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5711928274 9663676416 :=
  path (face J) hinv route1084 (by decide +kernel)

/-- n = 4958309 (mod 8388608): B = 5711972050 (mod 9663676416), clock 30, endpoint 686985443 + 1162261467 z. -/
def route1085 : Chain :=
  ⟨⟨5711972050, 9663676416⟩, 30, [], 30⟩

theorem line1085 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5711972050 9663676416 :=
  path (face J) hinv route1085 (by decide +kernel)

/-- n = 4958449 (mod 8388608): B = 5712133330 (mod 9663676416), clock 30, endpoint 687004841 + 1162261467 z. -/
def route1086 : Chain :=
  ⟨⟨5712133330, 9663676416⟩, 30, [], 30⟩

theorem line1086 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5712133330 9663676416 :=
  path (face J) hinv route1086 (by decide +kernel)

/-- n = 4958584 (mod 8388608): B = 5712288850 (mod 9663676416), clock 30, endpoint 76335950 + 129140163 z. -/
def route1087 : Chain :=
  ⟨⟨5712288850, 9663676416⟩, 30, [], 30⟩

theorem line1087 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5712288850 9663676416 :=
  path (face J) hinv route1087 (by decide +kernel)

/-- n = 4958596 (mod 8388608): B = 5712302674 (mod 9663676416), clock 30, endpoint 229008404 + 387420489 z. -/
def route1088 : Chain :=
  ⟨⟨5712302674, 9663676416⟩, 30, [], 30⟩

theorem line1088 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5712302674 9663676416 :=
  path (face J) hinv route1088 (by decide +kernel)

/-- n = 4958776 (mod 8388608): B = 5712510034 (mod 9663676416), clock 30, endpoint 687050147 + 1162261467 z. -/
def route1089 : Chain :=
  ⟨⟨5712510034, 9663676416⟩, 30, [], 30⟩

theorem line1089 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5712510034 9663676416 :=
  path (face J) hinv route1089 (by decide +kernel)

/-- n = 4958814 (mod 8388608): B = 5712553810 (mod 9663676416), clock 30, endpoint 687055412 + 1162261467 z. -/
def route1090 : Chain :=
  ⟨⟨5712553810, 9663676416⟩, 30, [], 30⟩

theorem line1090 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5712553810 9663676416 :=
  path (face J) hinv route1090 (by decide +kernel)

/-- n = 4959270 (mod 8388608): B = 5713079122 (mod 9663676416), clock 30, endpoint 687118592 + 1162261467 z. -/
def route1091 : Chain :=
  ⟨⟨5713079122, 9663676416⟩, 30, [], 30⟩

theorem line1091 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5713079122 9663676416 :=
  path (face J) hinv route1091 (by decide +kernel)

/-- n = 4959365 (mod 8388608): B = 5713188562 (mod 9663676416), clock 30, endpoint 2061395264 + 3486784401 z. -/
def route1092 : Chain :=
  ⟨⟨5713188562, 9663676416⟩, 30, [], 30⟩

theorem line1092 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5713188562 9663676416 :=
  path (face J) hinv route1092 (by decide +kernel)

/-- n = 4959384 (mod 8388608): B = 5713210450 (mod 9663676416), clock 30, endpoint 687134387 + 1162261467 z. -/
def route1093 : Chain :=
  ⟨⟨5713210450, 9663676416⟩, 30, [], 30⟩

theorem line1093 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5713210450 9663676416 :=
  path (face J) hinv route1093 (by decide +kernel)

/-- n = 4959395 (mod 8388608): B = 5713223122 (mod 9663676416), clock 30, endpoint 229045304 + 387420489 z. -/
def route1094 : Chain :=
  ⟨⟨5713223122, 9663676416⟩, 30, [], 30⟩

theorem line1094 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5713223122 9663676416 :=
  path (face J) hinv route1094 (by decide +kernel)

/-- n = 4959569 (mod 8388608): B = 5713423570 (mod 9663676416), clock 30, endpoint 687160019 + 1162261467 z. -/
def route1095 : Chain :=
  ⟨⟨5713423570, 9663676416⟩, 30, [], 30⟩

theorem line1095 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5713423570 9663676416 :=
  path (face J) hinv route1095 (by decide +kernel)

/-- n = 4959589 (mod 8388608): B = 5713446610 (mod 9663676416), clock 30, endpoint 687162791 + 1162261467 z. -/
def route1096 : Chain :=
  ⟨⟨5713446610, 9663676416⟩, 30, [], 30⟩

theorem line1096 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5713446610 9663676416 :=
  path (face J) hinv route1096 (by decide +kernel)

/-- n = 4959699 (mod 8388608): B = 5713573330 (mod 9663676416), clock 30, endpoint 229059344 + 387420489 z. -/
def route1097 : Chain :=
  ⟨⟨5713573330, 9663676416⟩, 30, [], 30⟩

theorem line1097 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5713573330 9663676416 :=
  path (face J) hinv route1097 (by decide +kernel)

/-- n = 4959919 (mod 8388608): B = 5713826770 (mod 9663676416), clock 30, endpoint 229069505 + 387420489 z. -/
def route1098 : Chain :=
  ⟨⟨5713826770, 9663676416⟩, 30, [], 30⟩

theorem line1098 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5713826770 9663676416 :=
  path (face J) hinv route1098 (by decide +kernel)

/-- n = 4959971 (mod 8388608): B = 5713886674 (mod 9663676416), clock 30, endpoint 229071908 + 387420489 z. -/
def route1099 : Chain :=
  ⟨⟨5713886674, 9663676416⟩, 30, [], 30⟩

theorem line1099 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5713886674 9663676416 :=
  path (face J) hinv route1099 (by decide +kernel)

/-- n = 4960007 (mod 8388608): B = 5713928146 (mod 9663676416), clock 30, endpoint 687220706 + 1162261467 z. -/
def route1100 : Chain :=
  ⟨⟨5713928146, 9663676416⟩, 30, [], 30⟩

theorem line1100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5713928146 9663676416 :=
  path (face J) hinv route1100 (by decide +kernel)

/-- n = 4960021 (mod 8388608): B = 5713944274 (mod 9663676416), clock 30, endpoint 687222650 + 1162261467 z. -/
def route1101 : Chain :=
  ⟨⟨5713944274, 9663676416⟩, 30, [], 30⟩

theorem line1101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5713944274 9663676416 :=
  path (face J) hinv route1101 (by decide +kernel)

/-- n = 4960064 (mod 8388608): B = 5713993810 (mod 9663676416), clock 30, endpoint 229076201 + 387420489 z. -/
def route1102 : Chain :=
  ⟨⟨5713993810, 9663676416⟩, 30, [], 30⟩

theorem line1102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5713993810 9663676416 :=
  path (face J) hinv route1102 (by decide +kernel)

/-- n = 4960145 (mod 8388608): B = 5714087122 (mod 9663676416), clock 30, endpoint 229079942 + 387420489 z. -/
def route1103 : Chain :=
  ⟨⟨5714087122, 9663676416⟩, 30, [], 30⟩

theorem line1103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5714087122 9663676416 :=
  path (face J) hinv route1103 (by decide +kernel)

/-- n = 4960383 (mod 8388608): B = 5714361298 (mod 9663676416), clock 30, endpoint 229090934 + 387420489 z. -/
def route1104 : Chain :=
  ⟨⟨5714361298, 9663676416⟩, 30, [], 30⟩

theorem line1104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5714361298 9663676416 :=
  path (face J) hinv route1104 (by decide +kernel)

/-- n = 4960590 (mod 8388608): B = 5714599762 (mod 9663676416), clock 30, endpoint 687301481 + 1162261467 z. -/
def route1105 : Chain :=
  ⟨⟨5714599762, 9663676416⟩, 30, [], 30⟩

theorem line1105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5714599762 9663676416 :=
  path (face J) hinv route1105 (by decide +kernel)

/-- n = 4960725 (mod 8388608): B = 5714755282 (mod 9663676416), clock 30, endpoint 229106729 + 387420489 z. -/
def route1106 : Chain :=
  ⟨⟨5714755282, 9663676416⟩, 30, [], 30⟩

theorem line1106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5714755282 9663676416 :=
  path (face J) hinv route1106 (by decide +kernel)

/-- n = 4960915 (mod 8388608): B = 5714974162 (mod 9663676416), clock 30, endpoint 229115504 + 387420489 z. -/
def route1107 : Chain :=
  ⟨⟨5714974162, 9663676416⟩, 30, [], 30⟩

theorem line1107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5714974162 9663676416 :=
  path (face J) hinv route1107 (by decide +kernel)

/-- n = 4961279 (mod 8388608): B = 5715393490 (mod 9663676416), clock 30, endpoint 687396944 + 1162261467 z. -/
def route1108 : Chain :=
  ⟨⟨5715393490, 9663676416⟩, 30, [], 30⟩

theorem line1108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5715393490 9663676416 :=
  path (face J) hinv route1108 (by decide +kernel)

/-- n = 4961687 (mod 8388608): B = 5715863506 (mod 9663676416), clock 30, endpoint 687453473 + 1162261467 z. -/
def route1109 : Chain :=
  ⟨⟨5715863506, 9663676416⟩, 30, [], 30⟩

theorem line1109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5715863506 9663676416 :=
  path (face J) hinv route1109 (by decide +kernel)

/-- n = 4961837 (mod 8388608): B = 5716036306 (mod 9663676416), clock 30, endpoint 25462010 + 43046721 z. -/
def route1110 : Chain :=
  ⟨⟨5716036306, 9663676416⟩, 30, [], 30⟩

theorem line1110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5716036306 9663676416 :=
  path (face J) hinv route1110 (by decide +kernel)

/-- n = 4962420 (mod 8388608): B = 5716707922 (mod 9663676416), clock 30, endpoint 229185011 + 387420489 z. -/
def route1111 : Chain :=
  ⟨⟨5716707922, 9663676416⟩, 30, [], 30⟩

theorem line1111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5716707922 9663676416 :=
  path (face J) hinv route1111 (by decide +kernel)

/-- n = 4962567 (mod 8388608): B = 5716877266 (mod 9663676416), clock 30, endpoint 76397267 + 129140163 z. -/
def route1112 : Chain :=
  ⟨⟨5716877266, 9663676416⟩, 30, [], 30⟩

theorem line1112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5716877266 9663676416 :=
  path (face J) hinv route1112 (by decide +kernel)

/-- n = 4962801 (mod 8388608): B = 5717146834 (mod 9663676416), clock 30, endpoint 687607820 + 1162261467 z. -/
def route1113 : Chain :=
  ⟨⟨5717146834, 9663676416⟩, 30, [], 30⟩

theorem line1113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5717146834 9663676416 :=
  path (face J) hinv route1113 (by decide +kernel)

/-- n = 4962855 (mod 8388608): B = 5717209042 (mod 9663676416), clock 30, endpoint 687615302 + 1162261467 z. -/
def route1114 : Chain :=
  ⟨⟨5717209042, 9663676416⟩, 30, [], 30⟩

theorem line1114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5717209042 9663676416 :=
  path (face J) hinv route1114 (by decide +kernel)

/-- n = 4962931 (mod 8388608): B = 5717296594 (mod 9663676416), clock 30, endpoint 687625832 + 1162261467 z. -/
def route1115 : Chain :=
  ⟨⟨5717296594, 9663676416⟩, 30, [], 30⟩

theorem line1115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5717296594 9663676416 :=
  path (face J) hinv route1115 (by decide +kernel)

/-- n = 4963205 (mod 8388608): B = 5717612242 (mod 9663676416), clock 30, endpoint 25469030 + 43046721 z. -/
def route1116 : Chain :=
  ⟨⟨5717612242, 9663676416⟩, 30, [], 30⟩

theorem line1116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5717612242 9663676416 :=
  path (face J) hinv route1116 (by decide +kernel)

/-- n = 4963446 (mod 8388608): B = 5717889874 (mod 9663676416), clock 30, endpoint 229232396 + 387420489 z. -/
def route1117 : Chain :=
  ⟨⟨5717889874, 9663676416⟩, 30, [], 30⟩

theorem line1117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5717889874 9663676416 :=
  path (face J) hinv route1117 (by decide +kernel)

/-- n = 4963555 (mod 8388608): B = 5718015442 (mod 9663676416), clock 30, endpoint 76412477 + 129140163 z. -/
def route1118 : Chain :=
  ⟨⟨5718015442, 9663676416⟩, 30, [], 30⟩

theorem line1118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5718015442 9663676416 :=
  path (face J) hinv route1118 (by decide +kernel)

/-- n = 4963556 (mod 8388608): B = 5718016594 (mod 9663676416), clock 30, endpoint 687712427 + 1162261467 z. -/
def route1119 : Chain :=
  ⟨⟨5718016594, 9663676416⟩, 30, [], 30⟩

theorem line1119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5718016594 9663676416 :=
  path (face J) hinv route1119 (by decide +kernel)

/-- n = 4963739 (mod 8388608): B = 5718227410 (mod 9663676416), clock 30, endpoint 687737783 + 1162261467 z. -/
def route1120 : Chain :=
  ⟨⟨5718227410, 9663676416⟩, 30, [], 30⟩

theorem line1120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5718227410 9663676416 :=
  path (face J) hinv route1120 (by decide +kernel)

/-- n = 4964011 (mod 8388608): B = 5718540754 (mod 9663676416), clock 30, endpoint 76419497 + 129140163 z. -/
def route1121 : Chain :=
  ⟨⟨5718540754, 9663676416⟩, 30, [], 30⟩

theorem line1121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5718540754 9663676416 :=
  path (face J) hinv route1121 (by decide +kernel)

/-- n = 4964142 (mod 8388608): B = 5718691666 (mod 9663676416), clock 30, endpoint 687793619 + 1162261467 z. -/
def route1122 : Chain :=
  ⟨⟨5718691666, 9663676416⟩, 30, [], 30⟩

theorem line1122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5718691666 9663676416 :=
  path (face J) hinv route1122 (by decide +kernel)

/-- n = 4964175 (mod 8388608): B = 5718729682 (mod 9663676416), clock 30, endpoint 229266065 + 387420489 z. -/
def route1123 : Chain :=
  ⟨⟨5718729682, 9663676416⟩, 30, [], 30⟩

theorem line1123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5718729682 9663676416 :=
  path (face J) hinv route1123 (by decide +kernel)

/-- n = 4964231 (mod 8388608): B = 5718794194 (mod 9663676416), clock 30, endpoint 25474295 + 43046721 z. -/
def route1124 : Chain :=
  ⟨⟨5718794194, 9663676416⟩, 30, [], 30⟩

theorem line1124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5718794194 9663676416 :=
  path (face J) hinv route1124 (by decide +kernel)

/-- n = 4964527 (mod 8388608): B = 5719135186 (mod 9663676416), clock 30, endpoint 687846962 + 1162261467 z. -/
def route1125 : Chain :=
  ⟨⟨5719135186, 9663676416⟩, 30, [], 30⟩

theorem line1125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5719135186 9663676416 :=
  path (face J) hinv route1125 (by decide +kernel)

/-- n = 4964631 (mod 8388608): B = 5719254994 (mod 9663676416), clock 30, endpoint 229287125 + 387420489 z. -/
def route1126 : Chain :=
  ⟨⟨5719254994, 9663676416⟩, 30, [], 30⟩

theorem line1126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5719254994 9663676416 :=
  path (face J) hinv route1126 (by decide +kernel)

/-- n = 4964695 (mod 8388608): B = 5719328722 (mod 9663676416), clock 30, endpoint 76430027 + 129140163 z. -/
def route1127 : Chain :=
  ⟨⟨5719328722, 9663676416⟩, 30, [], 30⟩

theorem line1127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5719328722 9663676416 :=
  path (face J) hinv route1127 (by decide +kernel)

/-- n = 4966722 (mod 8388608): B = 5721663826 (mod 9663676416), clock 30, endpoint 229383695 + 387420489 z. -/
def route1128 : Chain :=
  ⟨⟨5721663826, 9663676416⟩, 30, [], 30⟩

theorem line1128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5721663826 9663676416 :=
  path (face J) hinv route1128 (by decide +kernel)

/-- n = 4966853 (mod 8388608): B = 5721814738 (mod 9663676416), clock 30, endpoint 25487750 + 43046721 z. -/
def route1129 : Chain :=
  ⟨⟨5721814738, 9663676416⟩, 30, [], 30⟩

theorem line1129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5721814738 9663676416 :=
  path (face J) hinv route1129 (by decide +kernel)

/-- n = 4966995 (mod 8388608): B = 5721978322 (mod 9663676416), clock 30, endpoint 25488479 + 43046721 z. -/
def route1130 : Chain :=
  ⟨⟨5721978322, 9663676416⟩, 30, [], 30⟩

theorem line1130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5721978322 9663676416 :=
  path (face J) hinv route1130 (by decide +kernel)

/-- n = 4967000 (mod 8388608): B = 5721984082 (mod 9663676416), clock 30, endpoint 6193706411 + 10460353203 z. -/
def route1131 : Chain :=
  ⟨⟨5721984082, 9663676416⟩, 30, [], 30⟩

theorem line1131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5721984082 9663676416 :=
  path (face J) hinv route1131 (by decide +kernel)

/-- n = 4967013 (mod 8388608): B = 5721999058 (mod 9663676416), clock 30, endpoint 76465712 + 129140163 z. -/
def route1132 : Chain :=
  ⟨⟨5721999058, 9663676416⟩, 30, [], 30⟩

theorem line1132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5721999058 9663676416 :=
  path (face J) hinv route1132 (by decide +kernel)

/-- n = 4967550 (mod 8388608): B = 5722617682 (mod 9663676416), clock 30, endpoint 229421936 + 387420489 z. -/
def route1133 : Chain :=
  ⟨⟨5722617682, 9663676416⟩, 30, [], 30⟩

theorem line1133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5722617682 9663676416 :=
  path (face J) hinv route1133 (by decide +kernel)

/-- n = 4967634 (mod 8388608): B = 5722714450 (mod 9663676416), clock 30, endpoint 229425815 + 387420489 z. -/
def route1134 : Chain :=
  ⟨⟨5722714450, 9663676416⟩, 30, [], 30⟩

theorem line1134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5722714450 9663676416 :=
  path (face J) hinv route1134 (by decide +kernel)

/-- n = 4967651 (mod 8388608): B = 5722734034 (mod 9663676416), clock 30, endpoint 25491845 + 43046721 z. -/
def route1135 : Chain :=
  ⟨⟨5722734034, 9663676416⟩, 30, [], 30⟩

theorem line1135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5722734034 9663676416 :=
  path (face J) hinv route1135 (by decide +kernel)

/-- n = 4967672 (mod 8388608): B = 5722758226 (mod 9663676416), clock 30, endpoint 229427570 + 387420489 z. -/
def route1136 : Chain :=
  ⟨⟨5722758226, 9663676416⟩, 30, [], 30⟩

theorem line1136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5722758226 9663676416 :=
  path (face J) hinv route1136 (by decide +kernel)

/-- n = 4968041 (mod 8388608): B = 5723183314 (mod 9663676416), clock 30, endpoint 688333835 + 1162261467 z. -/
def route1137 : Chain :=
  ⟨⟨5723183314, 9663676416⟩, 30, [], 30⟩

theorem line1137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5723183314 9663676416 :=
  path (face J) hinv route1137 (by decide +kernel)

/-- n = 4968231 (mod 8388608): B = 5723402194 (mod 9663676416), clock 30, endpoint 688360160 + 1162261467 z. -/
def route1138 : Chain :=
  ⟨⟨5723402194, 9663676416⟩, 30, [], 30⟩

theorem line1138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5723402194 9663676416 :=
  path (face J) hinv route1138 (by decide +kernel)

/-- n = 4968421 (mod 8388608): B = 5723621074 (mod 9663676416), clock 30, endpoint 688386485 + 1162261467 z. -/
def route1139 : Chain :=
  ⟨⟨5723621074, 9663676416⟩, 30, [], 30⟩

theorem line1139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5723621074 9663676416 :=
  path (face J) hinv route1139 (by decide +kernel)

/-- n = 4968944 (mod 8388608): B = 5724223570 (mod 9663676416), clock 30, endpoint 76495439 + 129140163 z. -/
def route1140 : Chain :=
  ⟨⟨5724223570, 9663676416⟩, 30, [], 30⟩

theorem line1140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5724223570 9663676416 :=
  path (face J) hinv route1140 (by decide +kernel)

/-- n = 4969215 (mod 8388608): B = 5724535762 (mod 9663676416), clock 30, endpoint 229498832 + 387420489 z. -/
def route1141 : Chain :=
  ⟨⟨5724535762, 9663676416⟩, 30, [], 30⟩

theorem line1141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5724535762 9663676416 :=
  path (face J) hinv route1141 (by decide +kernel)

/-- n = 4970146 (mod 8388608): B = 5725608274 (mod 9663676416), clock 30, endpoint 688625489 + 1162261467 z. -/
def route1142 : Chain :=
  ⟨⟨5725608274, 9663676416⟩, 30, [], 30⟩

theorem line1142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5725608274 9663676416 :=
  path (face J) hinv route1142 (by decide +kernel)

/-- n = 4970286 (mod 8388608): B = 5725769554 (mod 9663676416), clock 30, endpoint 6197803958 + 10460353203 z. -/
def route1143 : Chain :=
  ⟨⟨5725769554, 9663676416⟩, 30, [], 30⟩

theorem line1143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5725769554 9663676416 :=
  path (face J) hinv route1143 (by decide +kernel)

/-- n = 4970545 (mod 8388608): B = 5726067922 (mod 9663676416), clock 30, endpoint 229560257 + 387420489 z. -/
def route1144 : Chain :=
  ⟨⟨5726067922, 9663676416⟩, 30, [], 30⟩

theorem line1144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5726067922 9663676416 :=
  path (face J) hinv route1144 (by decide +kernel)

/-- n = 4970638 (mod 8388608): B = 5726175058 (mod 9663676416), clock 30, endpoint 688693655 + 1162261467 z. -/
def route1145 : Chain :=
  ⟨⟨5726175058, 9663676416⟩, 30, [], 30⟩

theorem line1145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5726175058 9663676416 :=
  path (face J) hinv route1145 (by decide +kernel)

/-- n = 4970962 (mod 8388608): B = 5726548306 (mod 9663676416), clock 30, endpoint 2066215637 + 3486784401 z. -/
def route1146 : Chain :=
  ⟨⟨5726548306, 9663676416⟩, 30, [], 30⟩

theorem line1146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5726548306 9663676416 :=
  path (face J) hinv route1146 (by decide +kernel)

/-- n = 4971535 (mod 8388608): B = 5727208402 (mod 9663676416), clock 30, endpoint 76535327 + 129140163 z. -/
def route1147 : Chain :=
  ⟨⟨5727208402, 9663676416⟩, 30, [], 30⟩

theorem line1147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5727208402 9663676416 :=
  path (face J) hinv route1147 (by decide +kernel)

/-- n = 4972034 (mod 8388608): B = 5727783250 (mod 9663676416), clock 30, endpoint 229629026 + 387420489 z. -/
def route1148 : Chain :=
  ⟨⟨5727783250, 9663676416⟩, 30, [], 30⟩

theorem line1148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5727783250 9663676416 :=
  path (face J) hinv route1148 (by decide +kernel)

/-- n = 4972086 (mod 8388608): B = 5727843154 (mod 9663676416), clock 30, endpoint 2066682836 + 3486784401 z. -/
def route1149 : Chain :=
  ⟨⟨5727843154, 9663676416⟩, 30, [], 30⟩

theorem line1149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5727843154 9663676416 :=
  path (face J) hinv route1149 (by decide +kernel)

/-- n = 4972340 (mod 8388608): B = 5728135762 (mod 9663676416), clock 30, endpoint 76547720 + 129140163 z. -/
def route1150 : Chain :=
  ⟨⟨5728135762, 9663676416⟩, 30, [], 30⟩

theorem line1150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5728135762 9663676416 :=
  path (face J) hinv route1150 (by decide +kernel)

/-- n = 4972434 (mod 8388608): B = 5728244050 (mod 9663676416), clock 30, endpoint 2066827484 + 3486784401 z. -/
def route1151 : Chain :=
  ⟨⟨5728244050, 9663676416⟩, 30, [], 30⟩

theorem line1151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5728244050 9663676416 :=
  path (face J) hinv route1151 (by decide +kernel)

/-- n = 4972592 (mod 8388608): B = 5728426066 (mod 9663676416), clock 30, endpoint 76551599 + 129140163 z. -/
def route1152 : Chain :=
  ⟨⟨5728426066, 9663676416⟩, 30, [], 30⟩

theorem line1152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5728426066 9663676416 :=
  path (face J) hinv route1152 (by decide +kernel)

/-- n = 4973441 (mod 8388608): B = 5729404114 (mod 9663676416), clock 30, endpoint 229694006 + 387420489 z. -/
def route1153 : Chain :=
  ⟨⟨5729404114, 9663676416⟩, 30, [], 30⟩

theorem line1153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5729404114 9663676416 :=
  path (face J) hinv route1153 (by decide +kernel)

/-- n = 4973761 (mod 8388608): B = 5729772754 (mod 9663676416), clock 30, endpoint 689126354 + 1162261467 z. -/
def route1154 : Chain :=
  ⟨⟨5729772754, 9663676416⟩, 30, [], 30⟩

theorem line1154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5729772754 9663676416 :=
  path (face J) hinv route1154 (by decide +kernel)

/-- n = 4974150 (mod 8388608): B = 5730220882 (mod 9663676416), clock 30, endpoint 76575584 + 129140163 z. -/
def route1155 : Chain :=
  ⟨⟨5730220882, 9663676416⟩, 30, [], 30⟩

theorem line1155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5730220882 9663676416 :=
  path (face J) hinv route1155 (by decide +kernel)

/-- n = 4974302 (mod 8388608): B = 5730395986 (mod 9663676416), clock 30, endpoint 76577924 + 129140163 z. -/
def route1156 : Chain :=
  ⟨⟨5730395986, 9663676416⟩, 30, [], 30⟩

theorem line1156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5730395986 9663676416 :=
  path (face J) hinv route1156 (by decide +kernel)

/-- n = 4974611 (mod 8388608): B = 5730751954 (mod 9663676416), clock 30, endpoint 229748042 + 387420489 z. -/
def route1157 : Chain :=
  ⟨⟨5730751954, 9663676416⟩, 30, [], 30⟩

theorem line1157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5730751954 9663676416 :=
  path (face J) hinv route1157 (by decide +kernel)

/-- n = 4974722 (mod 8388608): B = 5730879826 (mod 9663676416), clock 30, endpoint 689259503 + 1162261467 z. -/
def route1158 : Chain :=
  ⟨⟨5730879826, 9663676416⟩, 30, [], 30⟩

theorem line1158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5730879826 9663676416 :=
  path (face J) hinv route1158 (by decide +kernel)

/-- n = 4974727 (mod 8388608): B = 5730885586 (mod 9663676416), clock 30, endpoint 76584467 + 129140163 z. -/
def route1159 : Chain :=
  ⟨⟨5730885586, 9663676416⟩, 30, [], 30⟩

theorem line1159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5730885586 9663676416 :=
  path (face J) hinv route1159 (by decide +kernel)

/-- n = 4974851 (mod 8388608): B = 5731028434 (mod 9663676416), clock 30, endpoint 689277377 + 1162261467 z. -/
def route1160 : Chain :=
  ⟨⟨5731028434, 9663676416⟩, 30, [], 30⟩

theorem line1160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5731028434 9663676416 :=
  path (face J) hinv route1160 (by decide +kernel)

/-- n = 4974961 (mod 8388608): B = 5731155154 (mod 9663676416), clock 30, endpoint 229764206 + 387420489 z. -/
def route1161 : Chain :=
  ⟨⟨5731155154, 9663676416⟩, 30, [], 30⟩

theorem line1161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5731155154 9663676416 :=
  path (face J) hinv route1161 (by decide +kernel)

/-- n = 4975064 (mod 8388608): B = 5731273810 (mod 9663676416), clock 30, endpoint 689306888 + 1162261467 z. -/
def route1162 : Chain :=
  ⟨⟨5731273810, 9663676416⟩, 30, [], 30⟩

theorem line1162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5731273810 9663676416 :=
  path (face J) hinv route1162 (by decide +kernel)

/-- n = 4975113 (mod 8388608): B = 5731330258 (mod 9663676416), clock 30, endpoint 229771226 + 387420489 z. -/
def route1163 : Chain :=
  ⟨⟨5731330258, 9663676416⟩, 30, [], 30⟩

theorem line1163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5731330258 9663676416 :=
  path (face J) hinv route1163 (by decide +kernel)

/-- n = 4975151 (mod 8388608): B = 5731374034 (mod 9663676416), clock 30, endpoint 229772981 + 387420489 z. -/
def route1164 : Chain :=
  ⟨⟨5731374034, 9663676416⟩, 30, [], 30⟩

theorem line1164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5731374034 9663676416 :=
  path (face J) hinv route1164 (by decide +kernel)

/-- n = 4975523 (mod 8388608): B = 5731802578 (mod 9663676416), clock 30, endpoint 229790162 + 387420489 z. -/
def route1165 : Chain :=
  ⟨⟨5731802578, 9663676416⟩, 30, [], 30⟩

theorem line1165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5731802578 9663676416 :=
  path (face J) hinv route1165 (by decide +kernel)

/-- n = 4975834 (mod 8388608): B = 5732160850 (mod 9663676416), clock 30, endpoint 2068240718 + 3486784401 z. -/
def route1166 : Chain :=
  ⟨⟨5732160850, 9663676416⟩, 30, [], 30⟩

theorem line1166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5732160850 9663676416 :=
  path (face J) hinv route1166 (by decide +kernel)

/-- n = 4975938 (mod 8388608): B = 5732280658 (mod 9663676416), clock 30, endpoint 689427983 + 1162261467 z. -/
def route1167 : Chain :=
  ⟨⟨5732280658, 9663676416⟩, 30, [], 30⟩

theorem line1167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5732280658 9663676416 :=
  path (face J) hinv route1167 (by decide +kernel)

/-- n = 4976024 (mod 8388608): B = 5732379730 (mod 9663676416), clock 30, endpoint 2068319693 + 3486784401 z. -/
def route1168 : Chain :=
  ⟨⟨5732379730, 9663676416⟩, 30, [], 30⟩

theorem line1168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5732379730 9663676416 :=
  path (face J) hinv route1168 (by decide +kernel)

/-- n = 4976063 (mod 8388608): B = 5732424658 (mod 9663676416), clock 30, endpoint 229815101 + 387420489 z. -/
def route1169 : Chain :=
  ⟨⟨5732424658, 9663676416⟩, 30, [], 30⟩

theorem line1169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5732424658 9663676416 :=
  path (face J) hinv route1169 (by decide +kernel)

/-- n = 4976301 (mod 8388608): B = 5732698834 (mod 9663676416), clock 30, endpoint 25536233 + 43046721 z. -/
def route1170 : Chain :=
  ⟨⟨5732698834, 9663676416⟩, 30, [], 30⟩

theorem line1170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5732698834 9663676416 :=
  path (face J) hinv route1170 (by decide +kernel)

/-- n = 4976982 (mod 8388608): B = 5733483346 (mod 9663676416), clock 30, endpoint 689572631 + 1162261467 z. -/
def route1171 : Chain :=
  ⟨⟨5733483346, 9663676416⟩, 30, [], 30⟩

theorem line1171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5733483346 9663676416 :=
  path (face J) hinv route1171 (by decide +kernel)

/-- n = 4977267 (mod 8388608): B = 5733811666 (mod 9663676416), clock 30, endpoint 2068836356 + 3486784401 z. -/
def route1172 : Chain :=
  ⟨⟨5733811666, 9663676416⟩, 30, [], 30⟩

theorem line1172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5733811666 9663676416 :=
  path (face J) hinv route1172 (by decide +kernel)

/-- n = 4977720 (mod 8388608): B = 5734333522 (mod 9663676416), clock 30, endpoint 229891628 + 387420489 z. -/
def route1173 : Chain :=
  ⟨⟨5734333522, 9663676416⟩, 30, [], 30⟩

theorem line1173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5734333522 9663676416 :=
  path (face J) hinv route1173 (by decide +kernel)

/-- n = 4977791 (mod 8388608): B = 5734415314 (mod 9663676416), clock 30, endpoint 76631636 + 129140163 z. -/
def route1174 : Chain :=
  ⟨⟨5734415314, 9663676416⟩, 30, [], 30⟩

theorem line1174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5734415314 9663676416 :=
  path (face J) hinv route1174 (by decide +kernel)

/-- n = 4978011 (mod 8388608): B = 5734668754 (mod 9663676416), clock 30, endpoint 25545008 + 43046721 z. -/
def route1175 : Chain :=
  ⟨⟨5734668754, 9663676416⟩, 30, [], 30⟩

theorem line1175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5734668754 9663676416 :=
  path (face J) hinv route1175 (by decide +kernel)

/-- n = 4978333 (mod 8388608): B = 5735039698 (mod 9663676416), clock 30, endpoint 229919939 + 387420489 z. -/
def route1176 : Chain :=
  ⟨⟨5735039698, 9663676416⟩, 30, [], 30⟩

theorem line1176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5735039698 9663676416 :=
  path (face J) hinv route1176 (by decide +kernel)

/-- n = 4978389 (mod 8388608): B = 5735104210 (mod 9663676416), clock 30, endpoint 76640843 + 129140163 z. -/
def route1177 : Chain :=
  ⟨⟨5735104210, 9663676416⟩, 30, [], 30⟩

theorem line1177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5735104210 9663676416 :=
  path (face J) hinv route1177 (by decide +kernel)

/-- n = 4979045 (mod 8388608): B = 5735859922 (mod 9663676416), clock 30, endpoint 76650941 + 129140163 z. -/
def route1178 : Chain :=
  ⟨⟨5735859922, 9663676416⟩, 30, [], 30⟩

theorem line1178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5735859922 9663676416 :=
  path (face J) hinv route1178 (by decide +kernel)

/-- n = 4979311 (mod 8388608): B = 5736166354 (mod 9663676416), clock 30, endpoint 76655036 + 129140163 z. -/
def route1179 : Chain :=
  ⟨⟨5736166354, 9663676416⟩, 30, [], 30⟩

theorem line1179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5736166354 9663676416 :=
  path (face J) hinv route1179 (by decide +kernel)

/-- n = 4979373 (mod 8388608): B = 5736237778 (mod 9663676416), clock 30, endpoint 6209135210 + 10460353203 z. -/
def route1180 : Chain :=
  ⟨⟨5736237778, 9663676416⟩, 30, [], 30⟩

theorem line1180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5736237778 9663676416 :=
  path (face J) hinv route1180 (by decide +kernel)

/-- n = 4979600 (mod 8388608): B = 5736499282 (mod 9663676416), clock 30, endpoint 25553162 + 43046721 z. -/
def route1181 : Chain :=
  ⟨⟨5736499282, 9663676416⟩, 30, [], 30⟩

theorem line1181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5736499282 9663676416 :=
  path (face J) hinv route1181 (by decide +kernel)

/-- n = 4980463 (mod 8388608): B = 5737493458 (mod 9663676416), clock 30, endpoint 230018312 + 387420489 z. -/
def route1182 : Chain :=
  ⟨⟨5737493458, 9663676416⟩, 30, [], 30⟩

theorem line1182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5737493458 9663676416 :=
  path (face J) hinv route1182 (by decide +kernel)

/-- n = 4980527 (mod 8388608): B = 5737567186 (mod 9663676416), clock 30, endpoint 76673756 + 129140163 z. -/
def route1183 : Chain :=
  ⟨⟨5737567186, 9663676416⟩, 30, [], 30⟩

theorem line1183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5737567186 9663676416 :=
  path (face J) hinv route1183 (by decide +kernel)

/-- n = 4980632 (mod 8388608): B = 5737688146 (mod 9663676416), clock 30, endpoint 690078347 + 1162261467 z. -/
def route1184 : Chain :=
  ⟨⟨5737688146, 9663676416⟩, 30, [], 30⟩

theorem line1184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5737688146 9663676416 :=
  path (face J) hinv route1184 (by decide +kernel)

/-- n = 4980793 (mod 8388608): B = 5737873618 (mod 9663676416), clock 30, endpoint 76677851 + 129140163 z. -/
def route1185 : Chain :=
  ⟨⟨5737873618, 9663676416⟩, 30, [], 30⟩

theorem line1185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5737873618 9663676416 :=
  path (face J) hinv route1185 (by decide +kernel)

/-- n = 4980805 (mod 8388608): B = 5737887442 (mod 9663676416), clock 30, endpoint 230034107 + 387420489 z. -/
def route1186 : Chain :=
  ⟨⟨5737887442, 9663676416⟩, 30, [], 30⟩

theorem line1186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5737887442 9663676416 :=
  path (face J) hinv route1186 (by decide +kernel)

/-- n = 4980854 (mod 8388608): B = 5737943890 (mod 9663676416), clock 30, endpoint 25559597 + 43046721 z. -/
def route1187 : Chain :=
  ⟨⟨5737943890, 9663676416⟩, 30, [], 30⟩

theorem line1187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5737943890 9663676416 :=
  path (face J) hinv route1187 (by decide +kernel)

/-- n = 4980869 (mod 8388608): B = 5737961170 (mod 9663676416), clock 30, endpoint 76679021 + 129140163 z. -/
def route1188 : Chain :=
  ⟨⟨5737961170, 9663676416⟩, 30, [], 30⟩

theorem line1188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5737961170 9663676416 :=
  path (face J) hinv route1188 (by decide +kernel)

/-- n = 4981066 (mod 8388608): B = 5738188114 (mod 9663676416), clock 30, endpoint 690138479 + 1162261467 z. -/
def route1189 : Chain :=
  ⟨⟨5738188114, 9663676416⟩, 30, [], 30⟩

theorem line1189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5738188114 9663676416 :=
  path (face J) hinv route1189 (by decide +kernel)

/-- n = 4981186 (mod 8388608): B = 5738326354 (mod 9663676416), clock 30, endpoint 230051702 + 387420489 z. -/
def route1190 : Chain :=
  ⟨⟨5738326354, 9663676416⟩, 30, [], 30⟩

theorem line1190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5738326354 9663676416 :=
  path (face J) hinv route1190 (by decide +kernel)

/-- n = 4981294 (mod 8388608): B = 5738450770 (mod 9663676416), clock 30, endpoint 690170069 + 1162261467 z. -/
def route1191 : Chain :=
  ⟨⟨5738450770, 9663676416⟩, 30, [], 30⟩

theorem line1191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5738450770 9663676416 :=
  path (face J) hinv route1191 (by decide +kernel)

/-- n = 4981460 (mod 8388608): B = 5738642002 (mod 9663676416), clock 30, endpoint 2070579206 + 3486784401 z. -/
def route1192 : Chain :=
  ⟨⟨5738642002, 9663676416⟩, 30, [], 30⟩

theorem line1192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5738642002 9663676416 :=
  path (face J) hinv route1192 (by decide +kernel)

/-- n = 4983262 (mod 8388608): B = 5740717906 (mod 9663676416), clock 30, endpoint 25571954 + 43046721 z. -/
def route1193 : Chain :=
  ⟨⟨5740717906, 9663676416⟩, 30, [], 30⟩

theorem line1193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5740717906 9663676416 :=
  path (face J) hinv route1193 (by decide +kernel)

/-- n = 4983303 (mod 8388608): B = 5740765138 (mod 9663676416), clock 30, endpoint 690448421 + 1162261467 z. -/
def route1194 : Chain :=
  ⟨⟨5740765138, 9663676416⟩, 30, [], 30⟩

theorem line1194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5740765138 9663676416 :=
  path (face J) hinv route1194 (by decide +kernel)

/-- n = 4984167 (mod 8388608): B = 5741760466 (mod 9663676416), clock 30, endpoint 690568130 + 1162261467 z. -/
def route1195 : Chain :=
  ⟨⟨5741760466, 9663676416⟩, 30, [], 30⟩

theorem line1195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5741760466 9663676416 :=
  path (face J) hinv route1195 (by decide +kernel)

/-- n = 4984367 (mod 8388608): B = 5741990866 (mod 9663676416), clock 30, endpoint 690595841 + 1162261467 z. -/
def route1196 : Chain :=
  ⟨⟨5741990866, 9663676416⟩, 30, [], 30⟩

theorem line1196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5741990866 9663676416 :=
  path (face J) hinv route1196 (by decide +kernel)

/-- n = 4984922 (mod 8388608): B = 5742630226 (mod 9663676416), clock 30, endpoint 690672737 + 1162261467 z. -/
def route1197 : Chain :=
  ⟨⟨5742630226, 9663676416⟩, 30, [], 30⟩

theorem line1197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5742630226 9663676416 :=
  path (face J) hinv route1197 (by decide +kernel)

/-- n = 4986522 (mod 8388608): B = 5744473426 (mod 9663676416), clock 30, endpoint 2072683262 + 3486784401 z. -/
def route1198 : Chain :=
  ⟨⟨5744473426, 9663676416⟩, 30, [], 30⟩

theorem line1198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5744473426 9663676416 :=
  path (face J) hinv route1198 (by decide +kernel)

/-- n = 4986643 (mod 8388608): B = 5744612818 (mod 9663676416), clock 30, endpoint 230303729 + 387420489 z. -/
def route1199 : Chain :=
  ⟨⟨5744612818, 9663676416⟩, 30, [], 30⟩

theorem line1199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5744612818 9663676416 :=
  path (face J) hinv route1199 (by decide +kernel)

/-- n = 4987512 (mod 8388608): B = 5745613906 (mod 9663676416), clock 30, endpoint 76781288 + 129140163 z. -/
def route1200 : Chain :=
  ⟨⟨5745613906, 9663676416⟩, 30, [], 30⟩

theorem line1200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5745613906 9663676416 :=
  path (face J) hinv route1200 (by decide +kernel)

/-- n = 4987904 (mod 8388608): B = 5746065490 (mod 9663676416), clock 30, endpoint 691085900 + 1162261467 z. -/
def route1201 : Chain :=
  ⟨⟨5746065490, 9663676416⟩, 30, [], 30⟩

theorem line1201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5746065490 9663676416 :=
  path (face J) hinv route1201 (by decide +kernel)

/-- n = 4988333 (mod 8388608): B = 5746559698 (mod 9663676416), clock 30, endpoint 8532659 + 14348907 z. -/
def route1202 : Chain :=
  ⟨⟨5746559698, 9663676416⟩, 30, [], 30⟩

theorem line1202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5746559698 9663676416 :=
  path (face J) hinv route1202 (by decide +kernel)

/-- n = 4988650 (mod 8388608): B = 5746924882 (mod 9663676416), clock 30, endpoint 2073567782 + 3486784401 z. -/
def route1203 : Chain :=
  ⟨⟨5746924882, 9663676416⟩, 30, [], 30⟩

theorem line1203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5746924882 9663676416 :=
  path (face J) hinv route1203 (by decide +kernel)

/-- n = 4989543 (mod 8388608): B = 5747953618 (mod 9663676416), clock 30, endpoint 691312988 + 1162261467 z. -/
def route1204 : Chain :=
  ⟨⟨5747953618, 9663676416⟩, 30, [], 30⟩

theorem line1204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5747953618 9663676416 :=
  path (face J) hinv route1204 (by decide +kernel)

/-- n = 4989645 (mod 8388608): B = 5748071122 (mod 9663676416), clock 30, endpoint 230442374 + 387420489 z. -/
def route1205 : Chain :=
  ⟨⟨5748071122, 9663676416⟩, 30, [], 30⟩

theorem line1205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5748071122 9663676416 :=
  path (face J) hinv route1205 (by decide +kernel)

/-- n = 4989987 (mod 8388608): B = 5748465106 (mod 9663676416), clock 30, endpoint 230458169 + 387420489 z. -/
def route1206 : Chain :=
  ⟨⟨5748465106, 9663676416⟩, 30, [], 30⟩

theorem line1206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5748465106 9663676416 :=
  path (face J) hinv route1206 (by decide +kernel)

/-- n = 4990215 (mod 8388608): B = 5748727762 (mod 9663676416), clock 30, endpoint 230468699 + 387420489 z. -/
def route1207 : Chain :=
  ⟨⟨5748727762, 9663676416⟩, 30, [], 30⟩

theorem line1207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5748727762 9663676416 :=
  path (face J) hinv route1207 (by decide +kernel)

/-- n = 4990554 (mod 8388608): B = 5749118290 (mod 9663676416), clock 30, endpoint 691453064 + 1162261467 z. -/
def route1208 : Chain :=
  ⟨⟨5749118290, 9663676416⟩, 30, [], 30⟩

theorem line1208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5749118290 9663676416 :=
  path (face J) hinv route1208 (by decide +kernel)

/-- n = 4990785 (mod 8388608): B = 5749384402 (mod 9663676416), clock 30, endpoint 230495024 + 387420489 z. -/
def route1209 : Chain :=
  ⟨⟨5749384402, 9663676416⟩, 30, [], 30⟩

theorem line1209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5749384402 9663676416 :=
  path (face J) hinv route1209 (by decide +kernel)

/-- n = 4990934 (mod 8388608): B = 5749556050 (mod 9663676416), clock 30, endpoint 691505714 + 1162261467 z. -/
def route1210 : Chain :=
  ⟨⟨5749556050, 9663676416⟩, 30, [], 30⟩

theorem line1210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5749556050 9663676416 :=
  path (face J) hinv route1210 (by decide +kernel)

/-- n = 4991314 (mod 8388608): B = 5749993810 (mod 9663676416), clock 30, endpoint 691558364 + 1162261467 z. -/
def route1211 : Chain :=
  ⟨⟨5749993810, 9663676416⟩, 30, [], 30⟩

theorem line1211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5749993810 9663676416 :=
  path (face J) hinv route1211 (by decide +kernel)

/-- n = 4991390 (mod 8388608): B = 5750081362 (mod 9663676416), clock 30, endpoint 691568894 + 1162261467 z. -/
def route1212 : Chain :=
  ⟨⟨5750081362, 9663676416⟩, 30, [], 30⟩

theorem line1212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5750081362 9663676416 :=
  path (face J) hinv route1212 (by decide +kernel)

/-- n = 4991791 (mod 8388608): B = 5750543314 (mod 9663676416), clock 30, endpoint 25615721 + 43046721 z. -/
def route1213 : Chain :=
  ⟨⟨5750543314, 9663676416⟩, 30, [], 30⟩

theorem line1213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5750543314 9663676416 :=
  path (face J) hinv route1213 (by decide +kernel)

/-- n = 4991846 (mod 8388608): B = 5750606674 (mod 9663676416), clock 30, endpoint 691632074 + 1162261467 z. -/
def route1214 : Chain :=
  ⟨⟨5750606674, 9663676416⟩, 30, [], 30⟩

theorem line1214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5750606674 9663676416 :=
  path (face J) hinv route1214 (by decide +kernel)

/-- n = 4991895 (mod 8388608): B = 5750663122 (mod 9663676416), clock 30, endpoint 230546288 + 387420489 z. -/
def route1215 : Chain :=
  ⟨⟨5750663122, 9663676416⟩, 30, [], 30⟩

theorem line1215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5750663122 9663676416 :=
  path (face J) hinv route1215 (by decide +kernel)

/-- n = 4992002 (mod 8388608): B = 5750786386 (mod 9663676416), clock 30, endpoint 2074961063 + 3486784401 z. -/
def route1216 : Chain :=
  ⟨⟨5750786386, 9663676416⟩, 30, [], 30⟩

theorem line1216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5750786386 9663676416 :=
  path (face J) hinv route1216 (by decide +kernel)

/-- n = 4992335 (mod 8388608): B = 5751170002 (mod 9663676416), clock 30, endpoint 691699826 + 1162261467 z. -/
def route1217 : Chain :=
  ⟨⟨5751170002, 9663676416⟩, 30, [], 30⟩

theorem line1217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5751170002 9663676416 :=
  path (face J) hinv route1217 (by decide +kernel)

/-- n = 4992389 (mod 8388608): B = 5751232210 (mod 9663676416), clock 30, endpoint 230569103 + 387420489 z. -/
def route1218 : Chain :=
  ⟨⟨5751232210, 9663676416⟩, 30, [], 30⟩

theorem line1218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5751232210 9663676416 :=
  path (face J) hinv route1218 (by decide +kernel)

/-- n = 4992503 (mod 8388608): B = 5751363538 (mod 9663676416), clock 30, endpoint 230574368 + 387420489 z. -/
def route1219 : Chain :=
  ⟨⟨5751363538, 9663676416⟩, 30, [], 30⟩

theorem line1219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5751363538 9663676416 :=
  path (face J) hinv route1219 (by decide +kernel)

/-- n = 4992617 (mod 8388608): B = 5751494866 (mod 9663676416), clock 30, endpoint 230579633 + 387420489 z. -/
def route1220 : Chain :=
  ⟨⟨5751494866, 9663676416⟩, 30, [], 30⟩

theorem line1220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5751494866 9663676416 :=
  path (face J) hinv route1220 (by decide +kernel)

/-- n = 4992824 (mod 8388608): B = 5751733330 (mod 9663676416), clock 30, endpoint 691767578 + 1162261467 z. -/
def route1221 : Chain :=
  ⟨⟨5751733330, 9663676416⟩, 30, [], 30⟩

theorem line1221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5751733330 9663676416 :=
  path (face J) hinv route1221 (by decide +kernel)

/-- n = 4992839 (mod 8388608): B = 5751750610 (mod 9663676416), clock 30, endpoint 76863296 + 129140163 z. -/
def route1222 : Chain :=
  ⟨⟨5751750610, 9663676416⟩, 30, [], 30⟩

theorem line1222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5751750610 9663676416 :=
  path (face J) hinv route1222 (by decide +kernel)

/-- n = 4993062 (mod 8388608): B = 5752007506 (mod 9663676416), clock 30, endpoint 691800554 + 1162261467 z. -/
def route1223 : Chain :=
  ⟨⟨5752007506, 9663676416⟩, 30, [], 30⟩

theorem line1223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5752007506 9663676416 :=
  path (face J) hinv route1223 (by decide +kernel)

/-- n = 4993529 (mod 8388608): B = 5752545490 (mod 9663676416), clock 30, endpoint 25624640 + 43046721 z. -/
def route1224 : Chain :=
  ⟨⟨5752545490, 9663676416⟩, 30, [], 30⟩

theorem line1224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5752545490 9663676416 :=
  path (face J) hinv route1224 (by decide +kernel)

/-- n = 4994339 (mod 8388608): B = 5753478610 (mod 9663676416), clock 30, endpoint 691977485 + 1162261467 z. -/
def route1225 : Chain :=
  ⟨⟨5753478610, 9663676416⟩, 30, [], 30⟩

theorem line1225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5753478610 9663676416 :=
  path (face J) hinv route1225 (by decide +kernel)

/-- n = 4994489 (mod 8388608): B = 5753651410 (mod 9663676416), clock 30, endpoint 8543189 + 14348907 z. -/
def route1226 : Chain :=
  ⟨⟨5753651410, 9663676416⟩, 30, [], 30⟩

theorem line1226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5753651410 9663676416 :=
  path (face J) hinv route1226 (by decide +kernel)

/-- n = 4994801 (mod 8388608): B = 5754010834 (mod 9663676416), clock 30, endpoint 76893500 + 129140163 z. -/
def route1227 : Chain :=
  ⟨⟨5754010834, 9663676416⟩, 30, [], 30⟩

theorem line1227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5754010834 9663676416 :=
  path (face J) hinv route1227 (by decide +kernel)

/-- n = 4994921 (mod 8388608): B = 5754149074 (mod 9663676416), clock 30, endpoint 692058122 + 1162261467 z. -/
def route1228 : Chain :=
  ⟨⟨5754149074, 9663676416⟩, 30, [], 30⟩

theorem line1228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5754149074 9663676416 :=
  path (face J) hinv route1228 (by decide +kernel)

/-- n = 4995143 (mod 8388608): B = 5754404818 (mod 9663676416), clock 30, endpoint 76898765 + 129140163 z. -/
def route1229 : Chain :=
  ⟨⟨5754404818, 9663676416⟩, 30, [], 30⟩

theorem line1229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5754404818 9663676416 :=
  path (face J) hinv route1229 (by decide +kernel)

/-- n = 4995219 (mod 8388608): B = 5754492370 (mod 9663676416), clock 30, endpoint 76899935 + 129140163 z. -/
def route1230 : Chain :=
  ⟨⟨5754492370, 9663676416⟩, 30, [], 30⟩

theorem line1230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5754492370 9663676416 :=
  path (face J) hinv route1230 (by decide +kernel)

/-- n = 4995370 (mod 8388608): B = 5754666322 (mod 9663676416), clock 30, endpoint 2076360995 + 3486784401 z. -/
def route1231 : Chain :=
  ⟨⟨5754666322, 9663676416⟩, 30, [], 30⟩

theorem line1231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5754666322 9663676416 :=
  path (face J) hinv route1231 (by decide +kernel)

/-- n = 4996359 (mod 8388608): B = 5755805650 (mod 9663676416), clock 30, endpoint 76917485 + 129140163 z. -/
def route1232 : Chain :=
  ⟨⟨5755805650, 9663676416⟩, 30, [], 30⟩

theorem line1232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5755805650 9663676416 :=
  path (face J) hinv route1232 (by decide +kernel)

/-- n = 4997504 (mod 8388608): B = 5757124690 (mod 9663676416), clock 30, endpoint 230805335 + 387420489 z. -/
def route1233 : Chain :=
  ⟨⟨5757124690, 9663676416⟩, 30, [], 30⟩

theorem line1233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5757124690 9663676416 :=
  path (face J) hinv route1233 (by decide +kernel)

/-- n = 4997846 (mod 8388608): B = 5757518674 (mod 9663676416), clock 30, endpoint 230821130 + 387420489 z. -/
def route1234 : Chain :=
  ⟨⟨5757518674, 9663676416⟩, 30, [], 30⟩

theorem line1234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5757518674 9663676416 :=
  path (face J) hinv route1234 (by decide +kernel)

/-- n = 4998386 (mod 8388608): B = 5758140754 (mod 9663676416), clock 30, endpoint 230846069 + 387420489 z. -/
def route1235 : Chain :=
  ⟨⟨5758140754, 9663676416⟩, 30, [], 30⟩

theorem line1235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5758140754 9663676416 :=
  path (face J) hinv route1235 (by decide +kernel)

/-- n = 4998791 (mod 8388608): B = 5758607314 (mod 9663676416), clock 30, endpoint 2077782959 + 3486784401 z. -/
def route1236 : Chain :=
  ⟨⟨5758607314, 9663676416⟩, 30, [], 30⟩

theorem line1236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5758607314 9663676416 :=
  path (face J) hinv route1236 (by decide +kernel)

/-- n = 4998910 (mod 8388608): B = 5758744402 (mod 9663676416), clock 30, endpoint 230870270 + 387420489 z. -/
def route1237 : Chain :=
  ⟨⟨5758744402, 9663676416⟩, 30, [], 30⟩

theorem line1237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5758744402 9663676416 :=
  path (face J) hinv route1237 (by decide +kernel)

/-- n = 4999135 (mod 8388608): B = 5759003602 (mod 9663676416), clock 30, endpoint 692641982 + 1162261467 z. -/
def route1238 : Chain :=
  ⟨⟨5759003602, 9663676416⟩, 30, [], 30⟩

theorem line1238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5759003602 9663676416 :=
  path (face J) hinv route1238 (by decide +kernel)

/-- n = 4999222 (mod 8388608): B = 5759103826 (mod 9663676416), clock 30, endpoint 230884679 + 387420489 z. -/
def route1239 : Chain :=
  ⟨⟨5759103826, 9663676416⟩, 30, [], 30⟩

theorem line1239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5759103826 9663676416 :=
  path (face J) hinv route1239 (by decide +kernel)

/-- n = 4999434 (mod 8388608): B = 5759348050 (mod 9663676416), clock 30, endpoint 692683409 + 1162261467 z. -/
def route1240 : Chain :=
  ⟨⟨5759348050, 9663676416⟩, 30, [], 30⟩

theorem line1240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5759348050 9663676416 :=
  path (face J) hinv route1240 (by decide +kernel)

/-- n = 4999454 (mod 8388608): B = 5759371090 (mod 9663676416), clock 30, endpoint 692686181 + 1162261467 z. -/
def route1241 : Chain :=
  ⟨⟨5759371090, 9663676416⟩, 30, [], 30⟩

theorem line1241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5759371090 9663676416 :=
  path (face J) hinv route1241 (by decide +kernel)

/-- n = 4999589 (mod 8388608): B = 5759526610 (mod 9663676416), clock 30, endpoint 76967210 + 129140163 z. -/
def route1242 : Chain :=
  ⟨⟨5759526610, 9663676416⟩, 30, [], 30⟩

theorem line1242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5759526610 9663676416 :=
  path (face J) hinv route1242 (by decide +kernel)

/-- n = 5000134 (mod 8388608): B = 5760154450 (mod 9663676416), clock 30, endpoint 230926799 + 387420489 z. -/
def route1243 : Chain :=
  ⟨⟨5760154450, 9663676416⟩, 30, [], 30⟩

theorem line1243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5760154450 9663676416 :=
  path (face J) hinv route1243 (by decide +kernel)

/-- n = 5001263 (mod 8388608): B = 5761455058 (mod 9663676416), clock 30, endpoint 692936822 + 1162261467 z. -/
def route1244 : Chain :=
  ⟨⟨5761455058, 9663676416⟩, 30, [], 30⟩

theorem line1244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5761455058 9663676416 :=
  path (face J) hinv route1244 (by decide +kernel)

/-- n = 5001703 (mod 8388608): B = 5761961938 (mod 9663676416), clock 30, endpoint 692997788 + 1162261467 z. -/
def route1245 : Chain :=
  ⟨⟨5761961938, 9663676416⟩, 30, [], 30⟩

theorem line1245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5761961938 9663676416 :=
  path (face J) hinv route1245 (by decide +kernel)

/-- n = 5001780 (mod 8388608): B = 5762050642 (mod 9663676416), clock 30, endpoint 693008453 + 1162261467 z. -/
def route1246 : Chain :=
  ⟨⟨5762050642, 9663676416⟩, 30, [], 30⟩

theorem line1246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5762050642 9663676416 :=
  path (face J) hinv route1246 (by decide +kernel)

/-- n = 5001922 (mod 8388608): B = 5762214226 (mod 9663676416), clock 30, endpoint 693028127 + 1162261467 z. -/
def route1247 : Chain :=
  ⟨⟨5762214226, 9663676416⟩, 30, [], 30⟩

theorem line1247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5762214226 9663676416 :=
  path (face J) hinv route1247 (by decide +kernel)

/-- n = 5002066 (mod 8388608): B = 5762380114 (mod 9663676416), clock 30, endpoint 77005343 + 129140163 z. -/
def route1248 : Chain :=
  ⟨⟨5762380114, 9663676416⟩, 30, [], 30⟩

theorem line1248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5762380114 9663676416 :=
  path (face J) hinv route1248 (by decide +kernel)

/-- n = 5002152 (mod 8388608): B = 5762479186 (mod 9663676416), clock 30, endpoint 693059996 + 1162261467 z. -/
def route1249 : Chain :=
  ⟨⟨5762479186, 9663676416⟩, 30, [], 30⟩

theorem line1249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5762479186 9663676416 :=
  path (face J) hinv route1249 (by decide +kernel)

/-- n = 5002226 (mod 8388608): B = 5762564434 (mod 9663676416), clock 30, endpoint 693070247 + 1162261467 z. -/
def route1250 : Chain :=
  ⟨⟨5762564434, 9663676416⟩, 30, [], 30⟩

theorem line1250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5762564434 9663676416 :=
  path (face J) hinv route1250 (by decide +kernel)

/-- n = 5002248 (mod 8388608): B = 5762589778 (mod 9663676416), clock 30, endpoint 693073295 + 1162261467 z. -/
def route1251 : Chain :=
  ⟨⟨5762589778, 9663676416⟩, 30, [], 30⟩

theorem line1251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5762589778 9663676416 :=
  path (face J) hinv route1251 (by decide +kernel)

/-- n = 5002494 (mod 8388608): B = 5762873170 (mod 9663676416), clock 30, endpoint 693107381 + 1162261467 z. -/
def route1252 : Chain :=
  ⟨⟨5762873170, 9663676416⟩, 30, [], 30⟩

theorem line1252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5762873170 9663676416 :=
  path (face J) hinv route1252 (by decide +kernel)

/-- n = 5002552 (mod 8388608): B = 5762939986 (mod 9663676416), clock 30, endpoint 693115415 + 1162261467 z. -/
def route1253 : Chain :=
  ⟨⟨5762939986, 9663676416⟩, 30, [], 30⟩

theorem line1253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5762939986 9663676416 :=
  path (face J) hinv route1253 (by decide +kernel)

/-- n = 5003223 (mod 8388608): B = 5763712978 (mod 9663676416), clock 30, endpoint 2079625151 + 3486784401 z. -/
def route1254 : Chain :=
  ⟨⟨5763712978, 9663676416⟩, 30, [], 30⟩

theorem line1254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5763712978 9663676416 :=
  path (face J) hinv route1254 (by decide +kernel)

/-- n = 5003572 (mod 8388608): B = 5764115026 (mod 9663676416), clock 30, endpoint 77028527 + 129140163 z. -/
def route1255 : Chain :=
  ⟨⟨5764115026, 9663676416⟩, 30, [], 30⟩

theorem line1255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5764115026 9663676416 :=
  path (face J) hinv route1255 (by decide +kernel)

/-- n = 5004103 (mod 8388608): B = 5764726738 (mod 9663676416), clock 30, endpoint 25678901 + 43046721 z. -/
def route1256 : Chain :=
  ⟨⟨5764726738, 9663676416⟩, 30, [], 30⟩

theorem line1256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5764726738 9663676416 :=
  path (face J) hinv route1256 (by decide +kernel)

/-- n = 5004320 (mod 8388608): B = 5764976722 (mod 9663676416), clock 30, endpoint 2080081127 + 3486784401 z. -/
def route1257 : Chain :=
  ⟨⟨5764976722, 9663676416⟩, 30, [], 30⟩

theorem line1257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5764976722 9663676416 :=
  path (face J) hinv route1257 (by decide +kernel)

/-- n = 5004406 (mod 8388608): B = 5765075794 (mod 9663676416), clock 30, endpoint 2080116875 + 3486784401 z. -/
def route1258 : Chain :=
  ⟨⟨5765075794, 9663676416⟩, 30, [], 30⟩

theorem line1258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5765075794 9663676416 :=
  path (face J) hinv route1258 (by decide +kernel)

/-- n = 5004610 (mod 8388608): B = 5765310802 (mod 9663676416), clock 30, endpoint 231133520 + 387420489 z. -/
def route1259 : Chain :=
  ⟨⟨5765310802, 9663676416⟩, 30, [], 30⟩

theorem line1259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5765310802 9663676416 :=
  path (face J) hinv route1259 (by decide +kernel)

/-- n = 5004724 (mod 8388608): B = 5765442130 (mod 9663676416), clock 30, endpoint 231138785 + 387420489 z. -/
def route1260 : Chain :=
  ⟨⟨5765442130, 9663676416⟩, 30, [], 30⟩

theorem line1260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5765442130 9663676416 :=
  path (face J) hinv route1260 (by decide +kernel)

/-- n = 5005166 (mod 8388608): B = 5765951314 (mod 9663676416), clock 30, endpoint 2080432775 + 3486784401 z. -/
def route1261 : Chain :=
  ⟨⟨5765951314, 9663676416⟩, 30, [], 30⟩

theorem line1261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5765951314 9663676416 :=
  path (face J) hinv route1261 (by decide +kernel)

/-- n = 5005218 (mod 8388608): B = 5766011218 (mod 9663676416), clock 30, endpoint 693484796 + 1162261467 z. -/
def route1262 : Chain :=
  ⟨⟨5766011218, 9663676416⟩, 30, [], 30⟩

theorem line1262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5766011218 9663676416 :=
  path (face J) hinv route1262 (by decide +kernel)

/-- n = 5005425 (mod 8388608): B = 5766249682 (mod 9663676416), clock 30, endpoint 693513476 + 1162261467 z. -/
def route1263 : Chain :=
  ⟨⟨5766249682, 9663676416⟩, 30, [], 30⟩

theorem line1263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5766249682 9663676416 :=
  path (face J) hinv route1263 (by decide +kernel)

/-- n = 5005767 (mod 8388608): B = 5766643666 (mod 9663676416), clock 30, endpoint 693560861 + 1162261467 z. -/
def route1264 : Chain :=
  ⟨⟨5766643666, 9663676416⟩, 30, [], 30⟩

theorem line1264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5766643666 9663676416 :=
  path (face J) hinv route1264 (by decide +kernel)

/-- n = 5005971 (mod 8388608): B = 5766878674 (mod 9663676416), clock 30, endpoint 231196376 + 387420489 z. -/
def route1265 : Chain :=
  ⟨⟨5766878674, 9663676416⟩, 30, [], 30⟩

theorem line1265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5766878674 9663676416 :=
  path (face J) hinv route1265 (by decide +kernel)

/-- n = 5006078 (mod 8388608): B = 5767001938 (mod 9663676416), clock 30, endpoint 2080811855 + 3486784401 z. -/
def route1266 : Chain :=
  ⟨⟨5767001938, 9663676416⟩, 30, [], 30⟩

theorem line1266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5767001938 9663676416 :=
  path (face J) hinv route1266 (by decide +kernel)

/-- n = 5006401 (mod 8388608): B = 5767374034 (mod 9663676416), clock 30, endpoint 693648704 + 1162261467 z. -/
def route1267 : Chain :=
  ⟨⟨5767374034, 9663676416⟩, 30, [], 30⟩

theorem line1267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5767374034 9663676416 :=
  path (face J) hinv route1267 (by decide +kernel)

/-- n = 5006655 (mod 8388608): B = 5767666642 (mod 9663676416), clock 30, endpoint 231227966 + 387420489 z. -/
def route1268 : Chain :=
  ⟨⟨5767666642, 9663676416⟩, 30, [], 30⟩

theorem line1268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5767666642 9663676416 :=
  path (face J) hinv route1268 (by decide +kernel)

/-- n = 5006707 (mod 8388608): B = 5767726546 (mod 9663676416), clock 30, endpoint 693691100 + 1162261467 z. -/
def route1269 : Chain :=
  ⟨⟨5767726546, 9663676416⟩, 30, [], 30⟩

theorem line1269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5767726546 9663676416 :=
  path (face J) hinv route1269 (by decide +kernel)

/-- n = 5006712 (mod 8388608): B = 5767732306 (mod 9663676416), clock 30, endpoint 693691796 + 1162261467 z. -/
def route1270 : Chain :=
  ⟨⟨5767732306, 9663676416⟩, 30, [], 30⟩

theorem line1270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5767732306 9663676416 :=
  path (face J) hinv route1270 (by decide +kernel)

/-- n = 5007417 (mod 8388608): B = 5768544466 (mod 9663676416), clock 30, endpoint 77087720 + 129140163 z. -/
def route1271 : Chain :=
  ⟨⟨5768544466, 9663676416⟩, 30, [], 30⟩

theorem line1271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5768544466 9663676416 :=
  path (face J) hinv route1271 (by decide +kernel)

/-- n = 5007423 (mod 8388608): B = 5768551378 (mod 9663676416), clock 30, endpoint 231263435 + 387420489 z. -/
def route1272 : Chain :=
  ⟨⟨5768551378, 9663676416⟩, 30, [], 30⟩

theorem line1272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5768551378 9663676416 :=
  path (face J) hinv route1272 (by decide +kernel)

/-- n = 5007467 (mod 8388608): B = 5768602066 (mod 9663676416), clock 30, endpoint 231265469 + 387420489 z. -/
def route1273 : Chain :=
  ⟨⟨5768602066, 9663676416⟩, 30, [], 30⟩

theorem line1273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5768602066 9663676416 :=
  path (face J) hinv route1273 (by decide +kernel)

/-- n = 5007602 (mod 8388608): B = 5768757586 (mod 9663676416), clock 30, endpoint 693815105 + 1162261467 z. -/
def route1274 : Chain :=
  ⟨⟨5768757586, 9663676416⟩, 30, [], 30⟩

theorem line1274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5768757586 9663676416 :=
  path (face J) hinv route1274 (by decide +kernel)

/-- n = 5007678 (mod 8388608): B = 5768845138 (mod 9663676416), clock 30, endpoint 693825635 + 1162261467 z. -/
def route1275 : Chain :=
  ⟨⟨5768845138, 9663676416⟩, 30, [], 30⟩

theorem line1275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5768845138 9663676416 :=
  path (face J) hinv route1275 (by decide +kernel)

/-- n = 5007758 (mod 8388608): B = 5768937298 (mod 9663676416), clock 30, endpoint 2081510156 + 3486784401 z. -/
def route1276 : Chain :=
  ⟨⟨5768937298, 9663676416⟩, 30, [], 30⟩

theorem line1276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5768937298 9663676416 :=
  path (face J) hinv route1276 (by decide +kernel)

/-- n = 5007863 (mod 8388608): B = 5769058258 (mod 9663676416), clock 30, endpoint 693851267 + 1162261467 z. -/
def route1277 : Chain :=
  ⟨⟨5769058258, 9663676416⟩, 30, [], 30⟩

theorem line1277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5769058258 9663676416 :=
  path (face J) hinv route1277 (by decide +kernel)

/-- n = 5008016 (mod 8388608): B = 5769234514 (mod 9663676416), clock 30, endpoint 231290822 + 387420489 z. -/
def route1278 : Chain :=
  ⟨⟨5769234514, 9663676416⟩, 30, [], 30⟩

theorem line1278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5769234514 9663676416 :=
  path (face J) hinv route1278 (by decide +kernel)

/-- n = 5008206 (mod 8388608): B = 5769453394 (mod 9663676416), clock 30, endpoint 231299597 + 387420489 z. -/
def route1279 : Chain :=
  ⟨⟨5769453394, 9663676416⟩, 30, [], 30⟩

theorem line1279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5769453394 9663676416 :=
  path (face J) hinv route1279 (by decide +kernel)

/-- n = 5008791 (mod 8388608): B = 5770127314 (mod 9663676416), clock 30, endpoint 231326615 + 387420489 z. -/
def route1280 : Chain :=
  ⟨⟨5770127314, 9663676416⟩, 30, [], 30⟩

theorem line1280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5770127314 9663676416 :=
  path (face J) hinv route1280 (by decide +kernel)

/-- n = 5008855 (mod 8388608): B = 5770201042 (mod 9663676416), clock 30, endpoint 2081966132 + 3486784401 z. -/
def route1281 : Chain :=
  ⟨⟨5770201042, 9663676416⟩, 30, [], 30⟩

theorem line1281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5770201042 9663676416 :=
  path (face J) hinv route1281 (by decide +kernel)

/-- n = 5009159 (mod 8388608): B = 5770551250 (mod 9663676416), clock 30, endpoint 2082092492 + 3486784401 z. -/
def route1282 : Chain :=
  ⟨⟨5770551250, 9663676416⟩, 30, [], 30⟩

theorem line1282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5770551250 9663676416 :=
  path (face J) hinv route1282 (by decide +kernel)

/-- n = 5009531 (mod 8388608): B = 5770979794 (mod 9663676416), clock 30, endpoint 77120264 + 129140163 z. -/
def route1283 : Chain :=
  ⟨⟨5770979794, 9663676416⟩, 30, [], 30⟩

theorem line1283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5770979794 9663676416 :=
  path (face J) hinv route1283 (by decide +kernel)

/-- n = 5009721 (mod 8388608): B = 5771198674 (mod 9663676416), clock 30, endpoint 77123189 + 129140163 z. -/
def route1284 : Chain :=
  ⟨⟨5771198674, 9663676416⟩, 30, [], 30⟩

theorem line1284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5771198674 9663676416 :=
  path (face J) hinv route1284 (by decide +kernel)

/-- n = 5009738 (mod 8388608): B = 5771218258 (mod 9663676416), clock 30, endpoint 6246999470 + 10460353203 z. -/
def route1285 : Chain :=
  ⟨⟨5771218258, 9663676416⟩, 30, [], 30⟩

theorem line1285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5771218258 9663676416 :=
  path (face J) hinv route1285 (by decide +kernel)

/-- n = 5009802 (mod 8388608): B = 5771291986 (mod 9663676416), clock 30, endpoint 231373307 + 387420489 z. -/
def route1286 : Chain :=
  ⟨⟨5771291986, 9663676416⟩, 30, [], 30⟩

theorem line1286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5771291986 9663676416 :=
  path (face J) hinv route1286 (by decide +kernel)

/-- n = 5010335 (mod 8388608): B = 5771906002 (mod 9663676416), clock 30, endpoint 694193768 + 1162261467 z. -/
def route1287 : Chain :=
  ⟨⟨5771906002, 9663676416⟩, 30, [], 30⟩

theorem line1287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5771906002 9663676416 :=
  path (face J) hinv route1287 (by decide +kernel)

/-- n = 5011407 (mod 8388608): B = 5773140946 (mod 9663676416), clock 30, endpoint 77149145 + 129140163 z. -/
def route1288 : Chain :=
  ⟨⟨5773140946, 9663676416⟩, 30, [], 30⟩

theorem line1288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5773140946 9663676416 :=
  path (face J) hinv route1288 (by decide +kernel)

/-- n = 5011505 (mod 8388608): B = 5773253842 (mod 9663676416), clock 30, endpoint 2083067624 + 3486784401 z. -/
def route1289 : Chain :=
  ⟨⟨5773253842, 9663676416⟩, 30, [], 30⟩

theorem line1289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5773253842 9663676416 :=
  path (face J) hinv route1289 (by decide +kernel)

/-- n = 5011550 (mod 8388608): B = 5773305682 (mod 9663676416), clock 30, endpoint 2083086335 + 3486784401 z. -/
def route1290 : Chain :=
  ⟨⟨5773305682, 9663676416⟩, 30, [], 30⟩

theorem line1290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5773305682 9663676416 :=
  path (face J) hinv route1290 (by decide +kernel)

/-- n = 5012067 (mod 8388608): B = 5773901266 (mod 9663676416), clock 30, endpoint 231477914 + 387420489 z. -/
def route1291 : Chain :=
  ⟨⟨5773901266, 9663676416⟩, 30, [], 30⟩

theorem line1291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5773901266 9663676416 :=
  path (face J) hinv route1291 (by decide +kernel)

/-- n = 5012381 (mod 8388608): B = 5774262994 (mod 9663676416), clock 30, endpoint 77164139 + 129140163 z. -/
def route1292 : Chain :=
  ⟨⟨5774262994, 9663676416⟩, 30, [], 30⟩

theorem line1292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5774262994 9663676416 :=
  path (face J) hinv route1292 (by decide +kernel)

/-- n = 5012744 (mod 8388608): B = 5774681170 (mod 9663676416), clock 30, endpoint 2083582622 + 3486784401 z. -/
def route1293 : Chain :=
  ⟨⟨5774681170, 9663676416⟩, 30, [], 30⟩

theorem line1293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5774681170 9663676416 :=
  path (face J) hinv route1293 (by decide +kernel)

/-- n = 5012920 (mod 8388608): B = 5774883922 (mod 9663676416), clock 30, endpoint 694551926 + 1162261467 z. -/
def route1294 : Chain :=
  ⟨⟨5774883922, 9663676416⟩, 30, [], 30⟩

theorem line1294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5774883922 9663676416 :=
  path (face J) hinv route1294 (by decide +kernel)

/-- n = 5012964 (mod 8388608): B = 5774934610 (mod 9663676416), clock 30, endpoint 231519341 + 387420489 z. -/
def route1295 : Chain :=
  ⟨⟨5774934610, 9663676416⟩, 30, [], 30⟩

theorem line1295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5774934610 9663676416 :=
  path (face J) hinv route1295 (by decide +kernel)

/-- n = 5013779 (mod 8388608): B = 5775873490 (mod 9663676416), clock 30, endpoint 25728554 + 43046721 z. -/
def route1296 : Chain :=
  ⟨⟨5775873490, 9663676416⟩, 30, [], 30⟩

theorem line1296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5775873490 9663676416 :=
  path (face J) hinv route1296 (by decide +kernel)

/-- n = 5013944 (mod 8388608): B = 5776063570 (mod 9663676416), clock 30, endpoint 231564602 + 387420489 z. -/
def route1297 : Chain :=
  ⟨⟨5776063570, 9663676416⟩, 30, [], 30⟩

theorem line1297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5776063570 9663676416 :=
  path (face J) hinv route1297 (by decide +kernel)

/-- n = 5014104 (mod 8388608): B = 5776247890 (mod 9663676416), clock 30, endpoint 231571991 + 387420489 z. -/
def route1298 : Chain :=
  ⟨⟨5776247890, 9663676416⟩, 30, [], 30⟩

theorem line1298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5776247890 9663676416 :=
  path (face J) hinv route1298 (by decide +kernel)

/-- n = 5014115 (mod 8388608): B = 5776260562 (mod 9663676416), clock 30, endpoint 694717499 + 1162261467 z. -/
def route1299 : Chain :=
  ⟨⟨5776260562, 9663676416⟩, 30, [], 30⟩

theorem line1299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5776260562 9663676416 :=
  path (face J) hinv route1299 (by decide +kernel)

/-- n = 5014364 (mod 8388608): B = 5776547410 (mod 9663676416), clock 30, endpoint 77194667 + 129140163 z. -/
def route1300 : Chain :=
  ⟨⟨5776547410, 9663676416⟩, 30, [], 30⟩

theorem line1300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5776547410 9663676416 :=
  path (face J) hinv route1300 (by decide +kernel)

/-- n = 5014803 (mod 8388608): B = 5777053138 (mod 9663676416), clock 30, endpoint 231604274 + 387420489 z. -/
def route1301 : Chain :=
  ⟨⟨5777053138, 9663676416⟩, 30, [], 30⟩

theorem line1301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5777053138 9663676416 :=
  path (face J) hinv route1301 (by decide +kernel)

/-- n = 5015054 (mod 8388608): B = 5777342290 (mod 9663676416), clock 30, endpoint 231615866 + 387420489 z. -/
def route1302 : Chain :=
  ⟨⟨5777342290, 9663676416⟩, 30, [], 30⟩

theorem line1302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5777342290 9663676416 :=
  path (face J) hinv route1302 (by decide +kernel)

/-- n = 5015147 (mod 8388608): B = 5777449426 (mod 9663676416), clock 30, endpoint 25735574 + 43046721 z. -/
def route1303 : Chain :=
  ⟨⟨5777449426, 9663676416⟩, 30, [], 30⟩

theorem line1303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5777449426 9663676416 :=
  path (face J) hinv route1303 (by decide +kernel)

/-- n = 5015160 (mod 8388608): B = 5777464402 (mod 9663676416), clock 30, endpoint 231620762 + 387420489 z. -/
def route1304 : Chain :=
  ⟨⟨5777464402, 9663676416⟩, 30, [], 30⟩

theorem line1304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5777464402 9663676416 :=
  path (face J) hinv route1304 (by decide +kernel)

/-- n = 5015400 (mod 8388608): B = 5777740882 (mod 9663676416), clock 30, endpoint 694895537 + 1162261467 z. -/
def route1305 : Chain :=
  ⟨⟨5777740882, 9663676416⟩, 30, [], 30⟩

theorem line1305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5777740882 9663676416 :=
  path (face J) hinv route1305 (by decide +kernel)

/-- n = 5015510 (mod 8388608): B = 5777867602 (mod 9663676416), clock 30, endpoint 231636926 + 387420489 z. -/
def route1306 : Chain :=
  ⟨⟨5777867602, 9663676416⟩, 30, [], 30⟩

theorem line1306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5777867602 9663676416 :=
  path (face J) hinv route1306 (by decide +kernel)

/-- n = 5015575 (mod 8388608): B = 5777942482 (mod 9663676416), clock 30, endpoint 694919783 + 1162261467 z. -/
def route1307 : Chain :=
  ⟨⟨5777942482, 9663676416⟩, 30, [], 30⟩

theorem line1307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5777942482 9663676416 :=
  path (face J) hinv route1307 (by decide +kernel)

/-- n = 5015962 (mod 8388608): B = 5778388306 (mod 9663676416), clock 30, endpoint 694973402 + 1162261467 z. -/
def route1308 : Chain :=
  ⟨⟨5778388306, 9663676416⟩, 30, [], 30⟩

theorem line1308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5778388306 9663676416 :=
  path (face J) hinv route1308 (by decide +kernel)

/-- n = 5016312 (mod 8388608): B = 5778791506 (mod 9663676416), clock 30, endpoint 695021897 + 1162261467 z. -/
def route1309 : Chain :=
  ⟨⟨5778791506, 9663676416⟩, 30, [], 30⟩

theorem line1309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5778791506 9663676416 :=
  path (face J) hinv route1309 (by decide +kernel)

/-- n = 5016711 (mod 8388608): B = 5779251154 (mod 9663676416), clock 30, endpoint 231692393 + 387420489 z. -/
def route1310 : Chain :=
  ⟨⟨5779251154, 9663676416⟩, 30, [], 30⟩

theorem line1310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5779251154 9663676416 :=
  path (face J) hinv route1310 (by decide +kernel)

/-- n = 5016759 (mod 8388608): B = 5779306450 (mod 9663676416), clock 30, endpoint 6255754454 + 10460353203 z. -/
def route1311 : Chain :=
  ⟨⟨5779306450, 9663676416⟩, 30, [], 30⟩

theorem line1311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5779306450 9663676416 :=
  path (face J) hinv route1311 (by decide +kernel)

/-- n = 5016789 (mod 8388608): B = 5779341010 (mod 9663676416), clock 30, endpoint 77231999 + 129140163 z. -/
def route1312 : Chain :=
  ⟨⟨5779341010, 9663676416⟩, 30, [], 30⟩

theorem line1312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5779341010 9663676416 :=
  path (face J) hinv route1312 (by decide +kernel)

/-- n = 5018058 (mod 8388608): B = 5780802898 (mod 9663676416), clock 30, endpoint 695263808 + 1162261467 z. -/
def route1313 : Chain :=
  ⟨⟨5780802898, 9663676416⟩, 30, [], 30⟩

theorem line1313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5780802898 9663676416 :=
  path (face J) hinv route1313 (by decide +kernel)

/-- n = 5018150 (mod 8388608): B = 5780908882 (mod 9663676416), clock 30, endpoint 77252951 + 129140163 z. -/
def route1314 : Chain :=
  ⟨⟨5780908882, 9663676416⟩, 30, [], 30⟩

theorem line1314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5780908882 9663676416 :=
  path (face J) hinv route1314 (by decide +kernel)

/-- n = 5018248 (mod 8388608): B = 5781021778 (mod 9663676416), clock 30, endpoint 695290133 + 1162261467 z. -/
def route1315 : Chain :=
  ⟨⟨5781021778, 9663676416⟩, 30, [], 30⟩

theorem line1315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5781021778 9663676416 :=
  path (face J) hinv route1315 (by decide +kernel)

/-- n = 5018384 (mod 8388608): B = 5781178450 (mod 9663676416), clock 30, endpoint 695308976 + 1162261467 z. -/
def route1316 : Chain :=
  ⟨⟨5781178450, 9663676416⟩, 30, [], 30⟩

theorem line1316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5781178450 9663676416 :=
  path (face J) hinv route1316 (by decide +kernel)

/-- n = 5018610 (mod 8388608): B = 5781438802 (mod 9663676416), clock 30, endpoint 2086020866 + 3486784401 z. -/
def route1317 : Chain :=
  ⟨⟨5781438802, 9663676416⟩, 30, [], 30⟩

theorem line1317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5781438802 9663676416 :=
  path (face J) hinv route1317 (by decide +kernel)

/-- n = 5018782 (mod 8388608): B = 5781636946 (mod 9663676416), clock 30, endpoint 695364122 + 1162261467 z. -/
def route1318 : Chain :=
  ⟨⟨5781636946, 9663676416⟩, 30, [], 30⟩

theorem line1318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5781636946 9663676416 :=
  path (face J) hinv route1318 (by decide +kernel)

/-- n = 5018834 (mod 8388608): B = 5781696850 (mod 9663676416), clock 30, endpoint 77263481 + 129140163 z. -/
def route1319 : Chain :=
  ⟨⟨5781696850, 9663676416⟩, 30, [], 30⟩

theorem line1319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5781696850 9663676416 :=
  path (face J) hinv route1319 (by decide +kernel)

/-- n = 5018856 (mod 8388608): B = 5781722194 (mod 9663676416), clock 30, endpoint 695374373 + 1162261467 z. -/
def route1320 : Chain :=
  ⟨⟨5781722194, 9663676416⟩, 30, [], 30⟩

theorem line1320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5781722194 9663676416 :=
  path (face J) hinv route1320 (by decide +kernel)

/-- n = 5019174 (mod 8388608): B = 5782088530 (mod 9663676416), clock 30, endpoint 18776297684 + 31381059609 z. -/
def route1321 : Chain :=
  ⟨⟨5782088530, 9663676416⟩, 30, [], 30⟩

theorem line1321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5782088530 9663676416 :=
  path (face J) hinv route1321 (by decide +kernel)

/-- n = 5019222 (mod 8388608): B = 5782143826 (mod 9663676416), clock 30, endpoint 2086275248 + 3486784401 z. -/
def route1322 : Chain :=
  ⟨⟨5782143826, 9663676416⟩, 30, [], 30⟩

theorem line1322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5782143826 9663676416 :=
  path (face J) hinv route1322 (by decide +kernel)

/-- n = 5019858 (mod 8388608): B = 5782876498 (mod 9663676416), clock 30, endpoint 2086539608 + 3486784401 z. -/
def route1323 : Chain :=
  ⟨⟨5782876498, 9663676416⟩, 30, [], 30⟩

theorem line1323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5782876498 9663676416 :=
  path (face J) hinv route1323 (by decide +kernel)

/-- n = 5019910 (mod 8388608): B = 5782936402 (mod 9663676416), clock 30, endpoint 231840137 + 387420489 z. -/
def route1324 : Chain :=
  ⟨⟨5782936402, 9663676416⟩, 30, [], 30⟩

theorem line1324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5782936402 9663676416 :=
  path (face J) hinv route1324 (by decide +kernel)

/-- n = 5020430 (mod 8388608): B = 5783535442 (mod 9663676416), clock 30, endpoint 77288051 + 129140163 z. -/
def route1325 : Chain :=
  ⟨⟨5783535442, 9663676416⟩, 30, [], 30⟩

theorem line1325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5783535442 9663676416 :=
  path (face J) hinv route1325 (by decide +kernel)

/-- n = 5020850 (mod 8388608): B = 5784019282 (mod 9663676416), clock 30, endpoint 695650646 + 1162261467 z. -/
def route1326 : Chain :=
  ⟨⟨5784019282, 9663676416⟩, 30, [], 30⟩

theorem line1326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5784019282 9663676416 :=
  path (face J) hinv route1326 (by decide +kernel)

/-- n = 5021663 (mod 8388608): B = 5784955858 (mod 9663676416), clock 30, endpoint 695763290 + 1162261467 z. -/
def route1327 : Chain :=
  ⟨⟨5784955858, 9663676416⟩, 30, [], 30⟩

theorem line1327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5784955858 9663676416 :=
  path (face J) hinv route1327 (by decide +kernel)

/-- n = 5022446 (mod 8388608): B = 5785857874 (mod 9663676416), clock 30, endpoint 695871776 + 1162261467 z. -/
def route1328 : Chain :=
  ⟨⟨5785857874, 9663676416⟩, 30, [], 30⟩

theorem line1328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5785857874 9663676416 :=
  path (face J) hinv route1328 (by decide +kernel)

/-- n = 5022499 (mod 8388608): B = 5785918930 (mod 9663676416), clock 30, endpoint 695879120 + 1162261467 z. -/
def route1329 : Chain :=
  ⟨⟨5785918930, 9663676416⟩, 30, [], 30⟩

theorem line1329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5785918930 9663676416 :=
  path (face J) hinv route1329 (by decide +kernel)

/-- n = 5022575 (mod 8388608): B = 5786006482 (mod 9663676416), clock 30, endpoint 695889650 + 1162261467 z. -/
def route1330 : Chain :=
  ⟨⟨5786006482, 9663676416⟩, 30, [], 30⟩

theorem line1330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5786006482 9663676416 :=
  path (face J) hinv route1330 (by decide +kernel)

/-- n = 5022674 (mod 8388608): B = 5786120530 (mod 9663676416), clock 30, endpoint 695903366 + 1162261467 z. -/
def route1331 : Chain :=
  ⟨⟨5786120530, 9663676416⟩, 30, [], 30⟩

theorem line1331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5786120530 9663676416 :=
  path (face J) hinv route1331 (by decide +kernel)

/-- n = 5023054 (mod 8388608): B = 5786558290 (mod 9663676416), clock 30, endpoint 695956016 + 1162261467 z. -/
def route1332 : Chain :=
  ⟨⟨5786558290, 9663676416⟩, 30, [], 30⟩

theorem line1332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5786558290 9663676416 :=
  path (face J) hinv route1332 (by decide +kernel)

/-- n = 5023358 (mod 8388608): B = 5786908498 (mod 9663676416), clock 30, endpoint 695998136 + 1162261467 z. -/
def route1333 : Chain :=
  ⟨⟨5786908498, 9663676416⟩, 30, [], 30⟩

theorem line1333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5786908498 9663676416 :=
  path (face J) hinv route1333 (by decide +kernel)

/-- n = 5023662 (mod 8388608): B = 5787258706 (mod 9663676416), clock 30, endpoint 696040256 + 1162261467 z. -/
def route1334 : Chain :=
  ⟨⟨5787258706, 9663676416⟩, 30, [], 30⟩

theorem line1334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5787258706 9663676416 :=
  path (face J) hinv route1334 (by decide +kernel)

/-- n = 5023890 (mod 8388608): B = 5787521362 (mod 9663676416), clock 30, endpoint 696071846 + 1162261467 z. -/
def route1335 : Chain :=
  ⟨⟨5787521362, 9663676416⟩, 30, [], 30⟩

theorem line1335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5787521362 9663676416 :=
  path (face J) hinv route1335 (by decide +kernel)

/-- n = 5023938 (mod 8388608): B = 5787576658 (mod 9663676416), clock 30, endpoint 2088235487 + 3486784401 z. -/
def route1336 : Chain :=
  ⟨⟨5787576658, 9663676416⟩, 30, [], 30⟩

theorem line1336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5787576658 9663676416 :=
  path (face J) hinv route1336 (by decide +kernel)

/-- n = 5024265 (mod 8388608): B = 5787953362 (mod 9663676416), clock 30, endpoint 696123803 + 1162261467 z. -/
def route1337 : Chain :=
  ⟨⟨5787953362, 9663676416⟩, 30, [], 30⟩

theorem line1337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5787953362 9663676416 :=
  path (face J) hinv route1337 (by decide +kernel)

/-- n = 5024325 (mod 8388608): B = 5788022482 (mod 9663676416), clock 30, endpoint 232044041 + 387420489 z. -/
def route1338 : Chain :=
  ⟨⟨5788022482, 9663676416⟩, 30, [], 30⟩

theorem line1338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5788022482 9663676416 :=
  path (face J) hinv route1338 (by decide +kernel)

/-- n = 5024361 (mod 8388608): B = 5788063954 (mod 9663676416), clock 30, endpoint 696137105 + 1162261467 z. -/
def route1339 : Chain :=
  ⟨⟨5788063954, 9663676416⟩, 30, [], 30⟩

theorem line1339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5788063954 9663676416 :=
  path (face J) hinv route1339 (by decide +kernel)

/-- n = 5024498 (mod 8388608): B = 5788221778 (mod 9663676416), clock 30, endpoint 696156086 + 1162261467 z. -/
def route1340 : Chain :=
  ⟨⟨5788221778, 9663676416⟩, 30, [], 30⟩

theorem line1340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5788221778 9663676416 :=
  path (face J) hinv route1340 (by decide +kernel)

/-- n = 5024503 (mod 8388608): B = 5788227538 (mod 9663676416), clock 30, endpoint 77350754 + 129140163 z. -/
def route1341 : Chain :=
  ⟨⟨5788227538, 9663676416⟩, 30, [], 30⟩

theorem line1341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5788227538 9663676416 :=
  path (face J) hinv route1341 (by decide +kernel)

/-- n = 5024571 (mod 8388608): B = 5788305874 (mod 9663676416), clock 30, endpoint 2864882 + 4782969 z. -/
def route1342 : Chain :=
  ⟨⟨5788305874, 9663676416⟩, 30, [], 30⟩

theorem line1342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5788305874 9663676416 :=
  path (face J) hinv route1342 (by decide +kernel)

/-- n = 5024741 (mod 8388608): B = 5788501714 (mod 9663676416), clock 30, endpoint 696189755 + 1162261467 z. -/
def route1343 : Chain :=
  ⟨⟨5788501714, 9663676416⟩, 30, [], 30⟩

theorem line1343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5788501714 9663676416 :=
  path (face J) hinv route1343 (by decide +kernel)

/-- n = 5024755 (mod 8388608): B = 5788517842 (mod 9663676416), clock 30, endpoint 77354633 + 129140163 z. -/
def route1344 : Chain :=
  ⟨⟨5788517842, 9663676416⟩, 30, [], 30⟩

theorem line1344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5788517842 9663676416 :=
  path (face J) hinv route1344 (by decide +kernel)

/-- n = 5024817 (mod 8388608): B = 5788589266 (mod 9663676416), clock 30, endpoint 696200285 + 1162261467 z. -/
def route1345 : Chain :=
  ⟨⟨5788589266, 9663676416⟩, 30, [], 30⟩

theorem line1345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5788589266 9663676416 :=
  path (face J) hinv route1345 (by decide +kernel)

/-- n = 5024931 (mod 8388608): B = 5788720594 (mod 9663676416), clock 30, endpoint 696216080 + 1162261467 z. -/
def route1346 : Chain :=
  ⟨⟨5788720594, 9663676416⟩, 30, [], 30⟩

theorem line1346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5788720594 9663676416 :=
  path (face J) hinv route1346 (by decide +kernel)

/-- n = 5025193 (mod 8388608): B = 5789022418 (mod 9663676416), clock 30, endpoint 25787126 + 43046721 z. -/
def route1347 : Chain :=
  ⟨⟨5789022418, 9663676416⟩, 30, [], 30⟩

theorem line1347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5789022418 9663676416 :=
  path (face J) hinv route1347 (by decide +kernel)

/-- n = 5025515 (mod 8388608): B = 5789393362 (mod 9663676416), clock 30, endpoint 77366333 + 129140163 z. -/
def route1348 : Chain :=
  ⟨⟨5789393362, 9663676416⟩, 30, [], 30⟩

theorem line1348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5789393362 9663676416 :=
  path (face J) hinv route1348 (by decide +kernel)

/-- n = 5025529 (mod 8388608): B = 5789409490 (mod 9663676416), clock 30, endpoint 77366549 + 129140163 z. -/
def route1349 : Chain :=
  ⟨⟨5789409490, 9663676416⟩, 30, [], 30⟩

theorem line1349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5789409490 9663676416 :=
  path (face J) hinv route1349 (by decide +kernel)

/-- n = 5026741 (mod 8388608): B = 5790805714 (mod 9663676416), clock 30, endpoint 232155620 + 387420489 z. -/
def route1350 : Chain :=
  ⟨⟨5790805714, 9663676416⟩, 30, [], 30⟩

theorem line1350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5790805714 9663676416 :=
  path (face J) hinv route1350 (by decide +kernel)

/-- n = 5026759 (mod 8388608): B = 5790826450 (mod 9663676416), clock 30, endpoint 232156451 + 387420489 z. -/
def route1351 : Chain :=
  ⟨⟨5790826450, 9663676416⟩, 30, [], 30⟩

theorem line1351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5790826450 9663676416 :=
  path (face J) hinv route1351 (by decide +kernel)

/-- n = 5026819 (mod 8388608): B = 5790895570 (mod 9663676416), clock 30, endpoint 232159223 + 387420489 z. -/
def route1352 : Chain :=
  ⟨⟨5790895570, 9663676416⟩, 30, [], 30⟩

theorem line1352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5790895570 9663676416 :=
  path (face J) hinv route1352 (by decide +kernel)

/-- n = 5027223 (mod 8388608): B = 5791360978 (mod 9663676416), clock 30, endpoint 2089600922 + 3486784401 z. -/
def route1353 : Chain :=
  ⟨⟨5791360978, 9663676416⟩, 30, [], 30⟩

theorem line1353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5791360978 9663676416 :=
  path (face J) hinv route1353 (by decide +kernel)

/-- n = 5028517 (mod 8388608): B = 5792851666 (mod 9663676416), clock 30, endpoint 77412548 + 129140163 z. -/
def route1354 : Chain :=
  ⟨⟨5792851666, 9663676416⟩, 30, [], 30⟩

theorem line1354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5792851666 9663676416 :=
  path (face J) hinv route1354 (by decide +kernel)

/-- n = 5028538 (mod 8388608): B = 5792875858 (mod 9663676416), clock 30, endpoint 2090147510 + 3486784401 z. -/
def route1355 : Chain :=
  ⟨⟨5792875858, 9663676416⟩, 30, [], 30⟩

theorem line1355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5792875858 9663676416 :=
  path (face J) hinv route1355 (by decide +kernel)

/-- n = 5028546 (mod 8388608): B = 5792885074 (mod 9663676416), clock 30, endpoint 696716945 + 1162261467 z. -/
def route1356 : Chain :=
  ⟨⟨5792885074, 9663676416⟩, 30, [], 30⟩

theorem line1356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5792885074 9663676416 :=
  path (face J) hinv route1356 (by decide +kernel)

/-- n = 5028859 (mod 8388608): B = 5793245650 (mod 9663676416), clock 30, endpoint 77417813 + 129140163 z. -/
def route1357 : Chain :=
  ⟨⟨5793245650, 9663676416⟩, 30, [], 30⟩

theorem line1357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5793245650 9663676416 :=
  path (face J) hinv route1357 (by decide +kernel)

/-- n = 5029199 (mod 8388608): B = 5793637330 (mod 9663676416), clock 30, endpoint 2090422262 + 3486784401 z. -/
def route1358 : Chain :=
  ⟨⟨5793637330, 9663676416⟩, 30, [], 30⟩

theorem line1358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5793637330 9663676416 :=
  path (face J) hinv route1358 (by decide +kernel)

/-- n = 5029327 (mod 8388608): B = 5793784786 (mod 9663676416), clock 30, endpoint 232275053 + 387420489 z. -/
def route1359 : Chain :=
  ⟨⟨5793784786, 9663676416⟩, 30, [], 30⟩

theorem line1359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5793784786 9663676416 :=
  path (face J) hinv route1359 (by decide +kernel)

/-- n = 5029427 (mod 8388608): B = 5793899986 (mod 9663676416), clock 30, endpoint 2090517032 + 3486784401 z. -/
def route1360 : Chain :=
  ⟨⟨5793899986, 9663676416⟩, 30, [], 30⟩

theorem line1360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5793899986 9663676416 :=
  path (face J) hinv route1360 (by decide +kernel)

/-- n = 5029624 (mod 8388608): B = 5794126930 (mod 9663676416), clock 30, endpoint 232288769 + 387420489 z. -/
def route1361 : Chain :=
  ⟨⟨5794126930, 9663676416⟩, 30, [], 30⟩

theorem line1361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5794126930 9663676416 :=
  path (face J) hinv route1361 (by decide +kernel)

/-- n = 5029733 (mod 8388608): B = 5794252498 (mod 9663676416), clock 30, endpoint 77431268 + 129140163 z. -/
def route1362 : Chain :=
  ⟨⟨5794252498, 9663676416⟩, 30, [], 30⟩

theorem line1362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5794252498 9663676416 :=
  path (face J) hinv route1362 (by decide +kernel)

/-- n = 5029890 (mod 8388608): B = 5794433362 (mod 9663676416), clock 30, endpoint 232301054 + 387420489 z. -/
def route1363 : Chain :=
  ⟨⟨5794433362, 9663676416⟩, 30, [], 30⟩

theorem line1363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5794433362 9663676416 :=
  path (face J) hinv route1363 (by decide +kernel)

/-- n = 5030232 (mod 8388608): B = 5794827346 (mod 9663676416), clock 30, endpoint 232316849 + 387420489 z. -/
def route1364 : Chain :=
  ⟨⟨5794827346, 9663676416⟩, 30, [], 30⟩

theorem line1364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5794827346 9663676416 :=
  path (face J) hinv route1364 (by decide +kernel)

/-- n = 5030317 (mod 8388608): B = 5794925266 (mod 9663676416), clock 30, endpoint 77440259 + 129140163 z. -/
def route1365 : Chain :=
  ⟨⟨5794925266, 9663676416⟩, 30, [], 30⟩

theorem line1365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5794925266 9663676416 :=
  path (face J) hinv route1365 (by decide +kernel)

/-- n = 5030392 (mod 8388608): B = 5795011666 (mod 9663676416), clock 30, endpoint 232324238 + 387420489 z. -/
def route1366 : Chain :=
  ⟨⟨5795011666, 9663676416⟩, 30, [], 30⟩

theorem line1366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5795011666 9663676416 :=
  path (face J) hinv route1366 (by decide +kernel)

/-- n = 5030772 (mod 8388608): B = 5795449426 (mod 9663676416), clock 30, endpoint 232341788 + 387420489 z. -/
def route1367 : Chain :=
  ⟨⟨5795449426, 9663676416⟩, 30, [], 30⟩

theorem line1367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5795449426 9663676416 :=
  path (face J) hinv route1367 (by decide +kernel)

/-- n = 5030962 (mod 8388608): B = 5795668306 (mod 9663676416), clock 30, endpoint 232350563 + 387420489 z. -/
def route1368 : Chain :=
  ⟨⟨5795668306, 9663676416⟩, 30, [], 30⟩

theorem line1368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5795668306 9663676416 :=
  path (face J) hinv route1368 (by decide +kernel)

/-- n = 5031027 (mod 8388608): B = 5795743186 (mod 9663676416), clock 30, endpoint 697060694 + 1162261467 z. -/
def route1369 : Chain :=
  ⟨⟨5795743186, 9663676416⟩, 30, [], 30⟩

theorem line1369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5795743186 9663676416 :=
  path (face J) hinv route1369 (by decide +kernel)

/-- n = 5031232 (mod 8388608): B = 5795979346 (mod 9663676416), clock 30, endpoint 697089098 + 1162261467 z. -/
def route1370 : Chain :=
  ⟨⟨5795979346, 9663676416⟩, 30, [], 30⟩

theorem line1370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5795979346 9663676416 :=
  path (face J) hinv route1370 (by decide +kernel)

/-- n = 5031315 (mod 8388608): B = 5796074962 (mod 9663676416), clock 30, endpoint 697100600 + 1162261467 z. -/
def route1371 : Chain :=
  ⟨⟨5796074962, 9663676416⟩, 30, [], 30⟩

theorem line1371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5796074962 9663676416 :=
  path (face J) hinv route1371 (by decide +kernel)

/-- n = 5031562 (mod 8388608): B = 5796359506 (mod 9663676416), clock 30, endpoint 232378274 + 387420489 z. -/
def route1372 : Chain :=
  ⟨⟨5796359506, 9663676416⟩, 30, [], 30⟩

theorem line1372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5796359506 9663676416 :=
  path (face J) hinv route1372 (by decide +kernel)

/-- n = 5032281 (mod 8388608): B = 5797187794 (mod 9663676416), clock 30, endpoint 697234439 + 1162261467 z. -/
def route1373 : Chain :=
  ⟨⟨5797187794, 9663676416⟩, 30, [], 30⟩

theorem line1373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5797187794 9663676416 :=
  path (face J) hinv route1373 (by decide +kernel)

/-- n = 5033814 (mod 8388608): B = 5798953810 (mod 9663676416), clock 30, endpoint 697446839 + 1162261467 z. -/
def route1374 : Chain :=
  ⟨⟨5798953810, 9663676416⟩, 30, [], 30⟩

theorem line1374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5798953810 9663676416 :=
  path (face J) hinv route1374 (by decide +kernel)

/-- n = 5033926 (mod 8388608): B = 5799082834 (mod 9663676416), clock 30, endpoint 232487453 + 387420489 z. -/
def route1375 : Chain :=
  ⟨⟨5799082834, 9663676416⟩, 30, [], 30⟩

theorem line1375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5799082834 9663676416 :=
  path (face J) hinv route1375 (by decide +kernel)

/-- n = 5034216 (mod 8388608): B = 5799416914 (mod 9663676416), clock 30, endpoint 697502537 + 1162261467 z. -/
def route1376 : Chain :=
  ⟨⟨5799416914, 9663676416⟩, 30, [], 30⟩

theorem line1376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5799416914 9663676416 :=
  path (face J) hinv route1376 (by decide +kernel)

/-- n = 5034232 (mod 8388608): B = 5799435346 (mod 9663676416), clock 30, endpoint 697504754 + 1162261467 z. -/
def route1377 : Chain :=
  ⟨⟨5799435346, 9663676416⟩, 30, [], 30⟩

theorem line1377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5799435346 9663676416 :=
  path (face J) hinv route1377 (by decide +kernel)

/-- n = 5034442 (mod 8388608): B = 5799677266 (mod 9663676416), clock 30, endpoint 2092601549 + 3486784401 z. -/
def route1378 : Chain :=
  ⟨⟨5799677266, 9663676416⟩, 30, [], 30⟩

theorem line1378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5799677266 9663676416 :=
  path (face J) hinv route1378 (by decide +kernel)

/-- n = 5034632 (mod 8388608): B = 5799896146 (mod 9663676416), clock 30, endpoint 2092680524 + 3486784401 z. -/
def route1379 : Chain :=
  ⟨⟨5799896146, 9663676416⟩, 30, [], 30⟩

theorem line1379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5799896146 9663676416 :=
  path (face J) hinv route1379 (by decide +kernel)

/-- n = 5034968 (mod 8388608): B = 5800283218 (mod 9663676416), clock 30, endpoint 2092820186 + 3486784401 z. -/
def route1380 : Chain :=
  ⟨⟨5800283218, 9663676416⟩, 30, [], 30⟩

theorem line1380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5800283218 9663676416 :=
  path (face J) hinv route1380 (by decide +kernel)

/-- n = 5035186 (mod 8388608): B = 5800534354 (mod 9663676416), clock 30, endpoint 2092910798 + 3486784401 z. -/
def route1381 : Chain :=
  ⟨⟨5800534354, 9663676416⟩, 30, [], 30⟩

theorem line1381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5800534354 9663676416 :=
  path (face J) hinv route1381 (by decide +kernel)

/-- n = 5035525 (mod 8388608): B = 5800924882 (mod 9663676416), clock 30, endpoint 25840145 + 43046721 z. -/
def route1382 : Chain :=
  ⟨⟨5800924882, 9663676416⟩, 30, [], 30⟩

theorem line1382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5800924882 9663676416 :=
  path (face J) hinv route1382 (by decide +kernel)

/-- n = 5035849 (mod 8388608): B = 5801298130 (mod 9663676416), clock 30, endpoint 232576265 + 387420489 z. -/
def route1383 : Chain :=
  ⟨⟨5801298130, 9663676416⟩, 30, [], 30⟩

theorem line1383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5801298130 9663676416 :=
  path (face J) hinv route1383 (by decide +kernel)

/-- n = 5036142 (mod 8388608): B = 5801635666 (mod 9663676416), clock 30, endpoint 2093308166 + 3486784401 z. -/
def route1384 : Chain :=
  ⟨⟨5801635666, 9663676416⟩, 30, [], 30⟩

theorem line1384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5801635666 9663676416 :=
  path (face J) hinv route1384 (by decide +kernel)

/-- n = 5036583 (mod 8388608): B = 5802143698 (mod 9663676416), clock 30, endpoint 697830491 + 1162261467 z. -/
def route1385 : Chain :=
  ⟨⟨5802143698, 9663676416⟩, 30, [], 30⟩

theorem line1385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5802143698 9663676416 :=
  path (face J) hinv route1385 (by decide +kernel)

/-- n = 5037266 (mod 8388608): B = 5802930514 (mod 9663676416), clock 30, endpoint 2093775365 + 3486784401 z. -/
def route1386 : Chain :=
  ⟨⟨5802930514, 9663676416⟩, 30, [], 30⟩

theorem line1386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5802930514 9663676416 :=
  path (face J) hinv route1386 (by decide +kernel)

/-- n = 5037483 (mod 8388608): B = 5803180498 (mod 9663676416), clock 30, endpoint 232651730 + 387420489 z. -/
def route1387 : Chain :=
  ⟨⟨5803180498, 9663676416⟩, 30, [], 30⟩

theorem line1387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5803180498 9663676416 :=
  path (face J) hinv route1387 (by decide +kernel)

/-- n = 5037939 (mod 8388608): B = 5803705810 (mod 9663676416), clock 30, endpoint 232672790 + 387420489 z. -/
def route1388 : Chain :=
  ⟨⟨5803705810, 9663676416⟩, 30, [], 30⟩

theorem line1388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5803705810 9663676416 :=
  path (face J) hinv route1388 (by decide +kernel)

/-- n = 5038053 (mod 8388608): B = 5803837138 (mod 9663676416), clock 30, endpoint 232678055 + 387420489 z. -/
def route1389 : Chain :=
  ⟨⟨5803837138, 9663676416⟩, 30, [], 30⟩

theorem line1389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5803837138 9663676416 :=
  path (face J) hinv route1389 (by decide +kernel)

/-- n = 5038065 (mod 8388608): B = 5803850962 (mod 9663676416), clock 30, endpoint 698035826 + 1162261467 z. -/
def route1390 : Chain :=
  ⟨⟨5803850962, 9663676416⟩, 30, [], 30⟩

theorem line1390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5803850962 9663676416 :=
  path (face J) hinv route1390 (by decide +kernel)

/-- n = 5038191 (mod 8388608): B = 5803996114 (mod 9663676416), clock 30, endpoint 698053283 + 1162261467 z. -/
def route1391 : Chain :=
  ⟨⟨5803996114, 9663676416⟩, 30, [], 30⟩

theorem line1391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5803996114 9663676416 :=
  path (face J) hinv route1391 (by decide +kernel)

/-- n = 5038283 (mod 8388608): B = 5804102098 (mod 9663676416), clock 30, endpoint 77562893 + 129140163 z. -/
def route1392 : Chain :=
  ⟨⟨5804102098, 9663676416⟩, 30, [], 30⟩

theorem line1392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5804102098 9663676416 :=
  path (face J) hinv route1392 (by decide +kernel)

/-- n = 5038506 (mod 8388608): B = 5804358994 (mod 9663676416), clock 30, endpoint 698096927 + 1162261467 z. -/
def route1393 : Chain :=
  ⟨⟨5804358994, 9663676416⟩, 30, [], 30⟩

theorem line1393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5804358994 9663676416 :=
  path (face J) hinv route1393 (by decide +kernel)

/-- n = 5038511 (mod 8388608): B = 5804364754 (mod 9663676416), clock 30, endpoint 698097620 + 1162261467 z. -/
def route1394 : Chain :=
  ⟨⟨5804364754, 9663676416⟩, 30, [], 30⟩

theorem line1394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5804364754 9663676416 :=
  path (face J) hinv route1394 (by decide +kernel)

/-- n = 5038734 (mod 8388608): B = 5804621650 (mod 9663676416), clock 30, endpoint 698128517 + 1162261467 z. -/
def route1395 : Chain :=
  ⟨⟨5804621650, 9663676416⟩, 30, [], 30⟩

theorem line1395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5804621650 9663676416 :=
  path (face J) hinv route1395 (by decide +kernel)

/-- n = 5038848 (mod 8388608): B = 5804752978 (mod 9663676416), clock 30, endpoint 698144312 + 1162261467 z. -/
def route1396 : Chain :=
  ⟨⟨5804752978, 9663676416⟩, 30, [], 30⟩

theorem line1396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5804752978 9663676416 :=
  path (face J) hinv route1396 (by decide +kernel)

/-- n = 5038935 (mod 8388608): B = 5804853202 (mod 9663676416), clock 30, endpoint 232718789 + 387420489 z. -/
def route1397 : Chain :=
  ⟨⟨5804853202, 9663676416⟩, 30, [], 30⟩

theorem line1397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5804853202 9663676416 :=
  path (face J) hinv route1397 (by decide +kernel)

/-- n = 5039342 (mod 8388608): B = 5805322066 (mod 9663676416), clock 30, endpoint 698212757 + 1162261467 z. -/
def route1398 : Chain :=
  ⟨⟨5805322066, 9663676416⟩, 30, [], 30⟩

theorem line1398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5805322066 9663676416 :=
  path (face J) hinv route1398 (by decide +kernel)

/-- n = 5039591 (mod 8388608): B = 5805608914 (mod 9663676416), clock 30, endpoint 8620337 + 14348907 z. -/
def route1399 : Chain :=
  ⟨⟨5805608914, 9663676416⟩, 30, [], 30⟩

theorem line1399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5805608914 9663676416 :=
  path (face J) hinv route1399 (by decide +kernel)

/-- n = 5039680 (mod 8388608): B = 5805711442 (mod 9663676416), clock 30, endpoint 232753196 + 387420489 z. -/
def route1400 : Chain :=
  ⟨⟨5805711442, 9663676416⟩, 30, [], 30⟩

theorem line1400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5805711442 9663676416 :=
  path (face J) hinv route1400 (by decide +kernel)

/-- n = 5039694 (mod 8388608): B = 5805727570 (mod 9663676416), clock 30, endpoint 2094784580 + 3486784401 z. -/
def route1401 : Chain :=
  ⟨⟨5805727570, 9663676416⟩, 30, [], 30⟩

theorem line1401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5805727570 9663676416 :=
  path (face J) hinv route1401 (by decide +kernel)

/-- n = 5039726 (mod 8388608): B = 5805764434 (mod 9663676416), clock 30, endpoint 2094797882 + 3486784401 z. -/
def route1402 : Chain :=
  ⟨⟨5805764434, 9663676416⟩, 30, [], 30⟩

theorem line1402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5805764434 9663676416 :=
  path (face J) hinv route1402 (by decide +kernel)

/-- n = 5039763 (mod 8388608): B = 5805807058 (mod 9663676416), clock 30, endpoint 232757030 + 387420489 z. -/
def route1403 : Chain :=
  ⟨⟨5805807058, 9663676416⟩, 30, [], 30⟩

theorem line1403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5805807058 9663676416 :=
  path (face J) hinv route1403 (by decide +kernel)

/-- n = 5039877 (mod 8388608): B = 5805938386 (mod 9663676416), clock 30, endpoint 232762295 + 387420489 z. -/
def route1404 : Chain :=
  ⟨⟨5805938386, 9663676416⟩, 30, [], 30⟩

theorem line1404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5805938386 9663676416 :=
  path (face J) hinv route1404 (by decide +kernel)

/-- n = 5040223 (mod 8388608): B = 5806336978 (mod 9663676416), clock 30, endpoint 698334821 + 1162261467 z. -/
def route1405 : Chain :=
  ⟨⟨5806336978, 9663676416⟩, 30, [], 30⟩

theorem line1405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5806336978 9663676416 :=
  path (face J) hinv route1405 (by decide +kernel)

/-- n = 5040306 (mod 8388608): B = 5806432594 (mod 9663676416), clock 30, endpoint 2095038962 + 3486784401 z. -/
def route1406 : Chain :=
  ⟨⟨5806432594, 9663676416⟩, 30, [], 30⟩

theorem line1406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5806432594 9663676416 :=
  path (face J) hinv route1406 (by decide +kernel)

/-- n = 5040514 (mod 8388608): B = 5806672210 (mod 9663676416), clock 30, endpoint 2095125419 + 3486784401 z. -/
def route1407 : Chain :=
  ⟨⟨5806672210, 9663676416⟩, 30, [], 30⟩

theorem line1407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5806672210 9663676416 :=
  path (face J) hinv route1407 (by decide +kernel)

/-- n = 5040541 (mod 8388608): B = 5806703314 (mod 9663676416), clock 30, endpoint 25865885 + 43046721 z. -/
def route1408 : Chain :=
  ⟨⟨5806703314, 9663676416⟩, 30, [], 30⟩

theorem line1408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5806703314 9663676416 :=
  path (face J) hinv route1408 (by decide +kernel)

/-- n = 5040590 (mod 8388608): B = 5806759762 (mod 9663676416), clock 30, endpoint 2095157009 + 3486784401 z. -/
def route1409 : Chain :=
  ⟨⟨5806759762, 9663676416⟩, 30, [], 30⟩

theorem line1409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5806759762 9663676416 :=
  path (face J) hinv route1409 (by decide +kernel)

/-- n = 5041383 (mod 8388608): B = 5807673298 (mod 9663676416), clock 30, endpoint 169734416645 + 282429536481 z. -/
def route1410 : Chain :=
  ⟨⟨5807673298, 9663676416⟩, 30, [], 30⟩

theorem line1410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5807673298 9663676416 :=
  path (face J) hinv route1410 (by decide +kernel)

/-- n = 5041402 (mod 8388608): B = 5807695186 (mod 9663676416), clock 30, endpoint 6286483568 + 10460353203 z. -/
def route1411 : Chain :=
  ⟨⟨5807695186, 9663676416⟩, 30, [], 30⟩

theorem line1411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5807695186 9663676416 :=
  path (face J) hinv route1411 (by decide +kernel)

/-- n = 5041694 (mod 8388608): B = 5808031570 (mod 9663676416), clock 30, endpoint 232846211 + 387420489 z. -/
def route1412 : Chain :=
  ⟨⟨5808031570, 9663676416⟩, 30, [], 30⟩

theorem line1412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5808031570 9663676416 :=
  path (face J) hinv route1412 (by decide +kernel)

/-- n = 5041727 (mod 8388608): B = 5808069586 (mod 9663676416), clock 30, endpoint 77615912 + 129140163 z. -/
def route1413 : Chain :=
  ⟨⟨5808069586, 9663676416⟩, 30, [], 30⟩

theorem line1413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5808069586 9663676416 :=
  path (face J) hinv route1413 (by decide +kernel)

/-- n = 5041903 (mod 8388608): B = 5808272338 (mod 9663676416), clock 30, endpoint 698567591 + 1162261467 z. -/
def route1414 : Chain :=
  ⟨⟨5808272338, 9663676416⟩, 30, [], 30⟩

theorem line1414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5808272338 9663676416 :=
  path (face J) hinv route1414 (by decide +kernel)

/-- n = 5042086 (mod 8388608): B = 5808483154 (mod 9663676416), clock 30, endpoint 6287336498 + 10460353203 z. -/
def route1415 : Chain :=
  ⟨⟨5808483154, 9663676416⟩, 30, [], 30⟩

theorem line1415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5808483154 9663676416 :=
  path (face J) hinv route1415 (by decide +kernel)

/-- n = 5042936 (mod 8388608): B = 5809462354 (mod 9663676416), clock 30, endpoint 2096132141 + 3486784401 z. -/
def route1416 : Chain :=
  ⟨⟨5809462354, 9663676416⟩, 30, [], 30⟩

theorem line1416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5809462354 9663676416 :=
  path (face J) hinv route1416 (by decide +kernel)

/-- n = 5043746 (mod 8388608): B = 5810395474 (mod 9663676416), clock 30, endpoint 232940981 + 387420489 z. -/
def route1417 : Chain :=
  ⟨⟨5810395474, 9663676416⟩, 30, [], 30⟩

theorem line1417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5810395474 9663676416 :=
  path (face J) hinv route1417 (by decide +kernel)

/-- n = 5043791 (mod 8388608): B = 5810447314 (mod 9663676416), clock 30, endpoint 232943060 + 387420489 z. -/
def route1418 : Chain :=
  ⟨⟨5810447314, 9663676416⟩, 30, [], 30⟩

theorem line1418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5810447314 9663676416 :=
  path (face J) hinv route1418 (by decide +kernel)

/-- n = 5044302 (mod 8388608): B = 5811035986 (mod 9663676416), clock 30, endpoint 698899976 + 1162261467 z. -/
def route1419 : Chain :=
  ⟨⟨5811035986, 9663676416⟩, 30, [], 30⟩

theorem line1419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5811035986 9663676416 :=
  path (face J) hinv route1419 (by decide +kernel)

/-- n = 5044316 (mod 8388608): B = 5811052114 (mod 9663676416), clock 30, endpoint 232967306 + 387420489 z. -/
def route1420 : Chain :=
  ⟨⟨5811052114, 9663676416⟩, 30, [], 30⟩

theorem line1420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5811052114 9663676416 :=
  path (face J) hinv route1420 (by decide +kernel)

/-- n = 5044408 (mod 8388608): B = 5811158098 (mod 9663676416), clock 30, endpoint 2096743988 + 3486784401 z. -/
def route1421 : Chain :=
  ⟨⟨5811158098, 9663676416⟩, 30, [], 30⟩

theorem line1421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5811158098 9663676416 :=
  path (face J) hinv route1421 (by decide +kernel)

/-- n = 5044575 (mod 8388608): B = 5811350482 (mod 9663676416), clock 30, endpoint 2096813405 + 3486784401 z. -/
def route1422 : Chain :=
  ⟨⟨5811350482, 9663676416⟩, 30, [], 30⟩

theorem line1422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5811350482 9663676416 :=
  path (face J) hinv route1422 (by decide +kernel)

/-- n = 5044584 (mod 8388608): B = 5811360850 (mod 9663676416), clock 30, endpoint 698939048 + 1162261467 z. -/
def route1423 : Chain :=
  ⟨⟨5811360850, 9663676416⟩, 30, [], 30⟩

theorem line1423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5811360850 9663676416 :=
  path (face J) hinv route1423 (by decide +kernel)

/-- n = 5044647 (mod 8388608): B = 5811433426 (mod 9663676416), clock 30, endpoint 2096843330 + 3486784401 z. -/
def route1424 : Chain :=
  ⟨⟨5811433426, 9663676416⟩, 30, [], 30⟩

theorem line1424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5811433426 9663676416 :=
  path (face J) hinv route1424 (by decide +kernel)

/-- n = 5044655 (mod 8388608): B = 5811442642 (mod 9663676416), clock 30, endpoint 6290539967 + 10460353203 z. -/
def route1425 : Chain :=
  ⟨⟨5811442642, 9663676416⟩, 30, [], 30⟩

theorem line1425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5811442642 9663676416 :=
  path (face J) hinv route1425 (by decide +kernel)

/-- n = 5045240 (mod 8388608): B = 5812116562 (mod 9663676416), clock 30, endpoint 699029939 + 1162261467 z. -/
def route1426 : Chain :=
  ⟨⟨5812116562, 9663676416⟩, 30, [], 30⟩

theorem line1426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5812116562 9663676416 :=
  path (face J) hinv route1426 (by decide +kernel)

/-- n = 5045768 (mod 8388608): B = 5812724818 (mod 9663676416), clock 30, endpoint 233034365 + 387420489 z. -/
def route1427 : Chain :=
  ⟨⟨5812724818, 9663676416⟩, 30, [], 30⟩

theorem line1427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5812724818 9663676416 :=
  path (face J) hinv route1427 (by decide +kernel)

/-- n = 5045798 (mod 8388608): B = 5812759378 (mod 9663676416), clock 30, endpoint 233035751 + 387420489 z. -/
def route1428 : Chain :=
  ⟨⟨5812759378, 9663676416⟩, 30, [], 30⟩

theorem line1428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5812759378 9663676416 :=
  path (face J) hinv route1428 (by decide +kernel)

/-- n = 5046018 (mod 8388608): B = 5813012818 (mod 9663676416), clock 30, endpoint 699137732 + 1162261467 z. -/
def route1429 : Chain :=
  ⟨⟨5813012818, 9663676416⟩, 30, [], 30⟩

theorem line1429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5813012818 9663676416 :=
  path (face J) hinv route1429 (by decide +kernel)

/-- n = 5046148 (mod 8388608): B = 5813162578 (mod 9663676416), clock 30, endpoint 233051915 + 387420489 z. -/
def route1430 : Chain :=
  ⟨⟨5813162578, 9663676416⟩, 30, [], 30⟩

theorem line1430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5813162578 9663676416 :=
  path (face J) hinv route1430 (by decide +kernel)

/-- n = 5046185 (mod 8388608): B = 5813205202 (mod 9663676416), clock 30, endpoint 233053625 + 387420489 z. -/
def route1431 : Chain :=
  ⟨⟨5813205202, 9663676416⟩, 30, [], 30⟩

theorem line1431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5813205202 9663676416 :=
  path (face J) hinv route1431 (by decide +kernel)

/-- n = 5046376 (mod 8388608): B = 5813425234 (mod 9663676416), clock 30, endpoint 233062445 + 387420489 z. -/
def route1432 : Chain :=
  ⟨⟨5813425234, 9663676416⟩, 30, [], 30⟩

theorem line1432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5813425234 9663676416 :=
  path (face J) hinv route1432 (by decide +kernel)

/-- n = 5046464 (mod 8388608): B = 5813526610 (mod 9663676416), clock 30, endpoint 6292795736 + 10460353203 z. -/
def route1433 : Chain :=
  ⟨⟨5813526610, 9663676416⟩, 30, [], 30⟩

theorem line1433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5813526610 9663676416 :=
  path (face J) hinv route1433 (by decide +kernel)

/-- n = 5046513 (mod 8388608): B = 5813583058 (mod 9663676416), clock 30, endpoint 2097618950 + 3486784401 z. -/
def route1434 : Chain :=
  ⟨⟨5813583058, 9663676416⟩, 30, [], 30⟩

theorem line1434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5813583058 9663676416 :=
  path (face J) hinv route1434 (by decide +kernel)

/-- n = 5046710 (mod 8388608): B = 5813810002 (mod 9663676416), clock 30, endpoint 233077871 + 387420489 z. -/
def route1435 : Chain :=
  ⟨⟨5813810002, 9663676416⟩, 30, [], 30⟩

theorem line1435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5813810002 9663676416 :=
  path (face J) hinv route1435 (by decide +kernel)

/-- n = 5046718 (mod 8388608): B = 5813819218 (mod 9663676416), clock 30, endpoint 233078240 + 387420489 z. -/
def route1436 : Chain :=
  ⟨⟨5813819218, 9663676416⟩, 30, [], 30⟩

theorem line1436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5813819218 9663676416 :=
  path (face J) hinv route1436 (by decide +kernel)

/-- n = 5046816 (mod 8388608): B = 5813932114 (mod 9663676416), clock 30, endpoint 699248297 + 1162261467 z. -/
def route1437 : Chain :=
  ⟨⟨5813932114, 9663676416⟩, 30, [], 30⟩

theorem line1437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5813932114 9663676416 :=
  path (face J) hinv route1437 (by decide +kernel)

/-- n = 5046836 (mod 8388608): B = 5813955154 (mod 9663676416), clock 30, endpoint 699251069 + 1162261467 z. -/
def route1438 : Chain :=
  ⟨⟨5813955154, 9663676416⟩, 30, [], 30⟩

theorem line1438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5813955154 9663676416 :=
  path (face J) hinv route1438 (by decide +kernel)

/-- n = 5047102 (mod 8388608): B = 5814261586 (mod 9663676416), clock 30, endpoint 699287924 + 1162261467 z. -/
def route1439 : Chain :=
  ⟨⟨5814261586, 9663676416⟩, 30, [], 30⟩

theorem line1439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5814261586 9663676416 :=
  path (face J) hinv route1439 (by decide +kernel)

/-- n = 5048111 (mod 8388608): B = 5815423954 (mod 9663676416), clock 30, endpoint 77714192 + 129140163 z. -/
def route1440 : Chain :=
  ⟨⟨5815423954, 9663676416⟩, 30, [], 30⟩

theorem line1440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5815423954 9663676416 :=
  path (face J) hinv route1440 (by decide +kernel)

/-- n = 5048567 (mod 8388608): B = 5815949266 (mod 9663676416), clock 30, endpoint 77721212 + 129140163 z. -/
def route1441 : Chain :=
  ⟨⟨5815949266, 9663676416⟩, 30, [], 30⟩

theorem line1441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5815949266 9663676416 :=
  path (face J) hinv route1441 (by decide +kernel)

/-- n = 5050117 (mod 8388608): B = 5817734866 (mod 9663676416), clock 30, endpoint 25915025 + 43046721 z. -/
def route1442 : Chain :=
  ⟨⟨5817734866, 9663676416⟩, 30, [], 30⟩

theorem line1442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5817734866 9663676416 :=
  path (face J) hinv route1442 (by decide +kernel)

/-- n = 5050254 (mod 8388608): B = 5817892690 (mod 9663676416), clock 30, endpoint 699724640 + 1162261467 z. -/
def route1443 : Chain :=
  ⟨⟨5817892690, 9663676416⟩, 30, [], 30⟩

theorem line1443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5817892690 9663676416 :=
  path (face J) hinv route1443 (by decide +kernel)

/-- n = 5050390 (mod 8388608): B = 5818049362 (mod 9663676416), clock 30, endpoint 699743483 + 1162261467 z. -/
def route1444 : Chain :=
  ⟨⟨5818049362, 9663676416⟩, 30, [], 30⟩

theorem line1444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5818049362 9663676416 :=
  path (face J) hinv route1444 (by decide +kernel)

/-- n = 5050738 (mod 8388608): B = 5818450258 (mod 9663676416), clock 30, endpoint 233263901 + 387420489 z. -/
def route1445 : Chain :=
  ⟨⟨5818450258, 9663676416⟩, 30, [], 30⟩

theorem line1445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5818450258 9663676416 :=
  path (face J) hinv route1445 (by decide +kernel)

/-- n = 5051719 (mod 8388608): B = 5819580370 (mod 9663676416), clock 30, endpoint 233309207 + 387420489 z. -/
def route1446 : Chain :=
  ⟨⟨5819580370, 9663676416⟩, 30, [], 30⟩

theorem line1446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5819580370 9663676416 :=
  path (face J) hinv route1446 (by decide +kernel)

/-- n = 5052783 (mod 8388608): B = 5820806098 (mod 9663676416), clock 30, endpoint 233358347 + 387420489 z. -/
def route1447 : Chain :=
  ⟨⟨5820806098, 9663676416⟩, 30, [], 30⟩

theorem line1447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5820806098 9663676416 :=
  path (face J) hinv route1447 (by decide +kernel)

/-- n = 5053246 (mod 8388608): B = 5821339474 (mod 9663676416), clock 30, endpoint 233379731 + 387420489 z. -/
def route1448 : Chain :=
  ⟨⟨5821339474, 9663676416⟩, 30, [], 30⟩

theorem line1448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5821339474 9663676416 :=
  path (face J) hinv route1448 (by decide +kernel)

/-- n = 5053931 (mod 8388608): B = 5822128594 (mod 9663676416), clock 30, endpoint 233411366 + 387420489 z. -/
def route1449 : Chain :=
  ⟨⟨5822128594, 9663676416⟩, 30, [], 30⟩

theorem line1449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5822128594 9663676416 :=
  path (face J) hinv route1449 (by decide +kernel)

/-- n = 5054799 (mod 8388608): B = 5823128530 (mod 9663676416), clock 30, endpoint 77817152 + 129140163 z. -/
def route1450 : Chain :=
  ⟨⟨5823128530, 9663676416⟩, 30, [], 30⟩

theorem line1450 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5823128530 9663676416 :=
  path (face J) hinv route1450 (by decide +kernel)

/-- n = 5054870 (mod 8388608): B = 5823210322 (mod 9663676416), clock 30, endpoint 700364198 + 1162261467 z. -/
def route1451 : Chain :=
  ⟨⟨5823210322, 9663676416⟩, 30, [], 30⟩

theorem line1451 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5823210322 9663676416 :=
  path (face J) hinv route1451 (by decide +kernel)

/-- n = 5055255 (mod 8388608): B = 5823653842 (mod 9663676416), clock 30, endpoint 77824172 + 129140163 z. -/
def route1452 : Chain :=
  ⟨⟨5823653842, 9663676416⟩, 30, [], 30⟩

theorem line1452 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5823653842 9663676416 :=
  path (face J) hinv route1452 (by decide +kernel)

/-- n = 5055603 (mod 8388608): B = 5824054738 (mod 9663676416), clock 30, endpoint 233488586 + 387420489 z. -/
def route1453 : Chain :=
  ⟨⟨5824054738, 9663676416⟩, 30, [], 30⟩

theorem line1453 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5824054738 9663676416 :=
  path (face J) hinv route1453 (by decide +kernel)

/-- n = 5055717 (mod 8388608): B = 5824186066 (mod 9663676416), clock 30, endpoint 233493851 + 387420489 z. -/
def route1454 : Chain :=
  ⟨⟨5824186066, 9663676416⟩, 30, [], 30⟩

theorem line1454 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5824186066 9663676416 :=
  path (face J) hinv route1454 (by decide +kernel)

/-- n = 5055823 (mod 8388608): B = 5824308178 (mod 9663676416), clock 30, endpoint 233498747 + 387420489 z. -/
def route1455 : Chain :=
  ⟨⟨5824308178, 9663676416⟩, 30, [], 30⟩

theorem line1455 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5824308178 9663676416 :=
  path (face J) hinv route1455 (by decide +kernel)

/-- n = 5055831 (mod 8388608): B = 5824317394 (mod 9663676416), clock 30, endpoint 233499116 + 387420489 z. -/
def route1456 : Chain :=
  ⟨⟨5824317394, 9663676416⟩, 30, [], 30⟩

theorem line1456 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5824317394 9663676416 :=
  path (face J) hinv route1456 (by decide +kernel)

/-- n = 5056135 (mod 8388608): B = 5824667602 (mod 9663676416), clock 30, endpoint 233513156 + 387420489 z. -/
def route1457 : Chain :=
  ⟨⟨5824667602, 9663676416⟩, 30, [], 30⟩

theorem line1457 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5824667602 9663676416 :=
  path (face J) hinv route1457 (by decide +kernel)

/-- n = 5056152 (mod 8388608): B = 5824687186 (mod 9663676416), clock 30, endpoint 700541822 + 1162261467 z. -/
def route1458 : Chain :=
  ⟨⟨5824687186, 9663676416⟩, 30, [], 30⟩

theorem line1458 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5824687186 9663676416 :=
  path (face J) hinv route1458 (by decide +kernel)

/-- n = 5056279 (mod 8388608): B = 5824833490 (mod 9663676416), clock 30, endpoint 233519807 + 387420489 z. -/
def route1459 : Chain :=
  ⟨⟨5824833490, 9663676416⟩, 30, [], 30⟩

theorem line1459 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5824833490 9663676416 :=
  path (face J) hinv route1459 (by decide +kernel)

/-- n = 5056367 (mod 8388608): B = 5824934866 (mod 9663676416), clock 30, endpoint 700571612 + 1162261467 z. -/
def route1460 : Chain :=
  ⟨⟨5824934866, 9663676416⟩, 30, [], 30⟩

theorem line1460 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5824934866 9663676416 :=
  path (face J) hinv route1460 (by decide +kernel)

/-- n = 5056591 (mod 8388608): B = 5825192914 (mod 9663676416), clock 30, endpoint 233534216 + 387420489 z. -/
def route1461 : Chain :=
  ⟨⟨5825192914, 9663676416⟩, 30, [], 30⟩

theorem line1461 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5825192914 9663676416 :=
  path (face J) hinv route1461 (by decide +kernel)

/-- n = 5056661 (mod 8388608): B = 5825273554 (mod 9663676416), clock 30, endpoint 77845817 + 129140163 z. -/
def route1462 : Chain :=
  ⟨⟨5825273554, 9663676416⟩, 30, [], 30⟩

theorem line1462 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5825273554 9663676416 :=
  path (face J) hinv route1462 (by decide +kernel)

/-- n = 5056933 (mod 8388608): B = 5825586898 (mod 9663676416), clock 30, endpoint 233550011 + 387420489 z. -/
def route1463 : Chain :=
  ⟨⟨5825586898, 9663676416⟩, 30, [], 30⟩

theorem line1463 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5825586898 9663676416 :=
  path (face J) hinv route1463 (by decide +kernel)

/-- n = 5056950 (mod 8388608): B = 5825606482 (mod 9663676416), clock 30, endpoint 700652387 + 1162261467 z. -/
def route1464 : Chain :=
  ⟨⟨5825606482, 9663676416⟩, 30, [], 30⟩

theorem line1464 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5825606482 9663676416 :=
  path (face J) hinv route1464 (by decide +kernel)

/-- n = 5056965 (mod 8388608): B = 5825623762 (mod 9663676416), clock 30, endpoint 77850497 + 129140163 z. -/
def route1465 : Chain :=
  ⟨⟨5825623762, 9663676416⟩, 30, [], 30⟩

theorem line1465 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5825623762 9663676416 :=
  path (face J) hinv route1465 (by decide +kernel)

/-- n = 5057640 (mod 8388608): B = 5826401362 (mod 9663676416), clock 30, endpoint 233582663 + 387420489 z. -/
def route1466 : Chain :=
  ⟨⟨5826401362, 9663676416⟩, 30, [], 30⟩

theorem line1466 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5826401362 9663676416 :=
  path (face J) hinv route1466 (by decide +kernel)

/-- n = 5057877 (mod 8388608): B = 5826674386 (mod 9663676416), clock 30, endpoint 77864537 + 129140163 z. -/
def route1467 : Chain :=
  ⟨⟨5826674386, 9663676416⟩, 30, [], 30⟩

theorem line1467 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5826674386 9663676416 :=
  path (face J) hinv route1467 (by decide +kernel)

/-- n = 5058575 (mod 8388608): B = 5827478482 (mod 9663676416), clock 30, endpoint 77875283 + 129140163 z. -/
def route1468 : Chain :=
  ⟨⟨5827478482, 9663676416⟩, 30, [], 30⟩

theorem line1468 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5827478482 9663676416 :=
  path (face J) hinv route1468 (by decide +kernel)

/-- n = 5058578 (mod 8388608): B = 5827481938 (mod 9663676416), clock 30, endpoint 2102633849 + 3486784401 z. -/
def route1469 : Chain :=
  ⟨⟨5827481938, 9663676416⟩, 30, [], 30⟩

theorem line1469 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5827481938 9663676416 :=
  path (face J) hinv route1469 (by decide +kernel)

/-- n = 5058731 (mod 8388608): B = 5827658194 (mod 9663676416), clock 30, endpoint 700899149 + 1162261467 z. -/
def route1470 : Chain :=
  ⟨⟨5827658194, 9663676416⟩, 30, [], 30⟩

theorem line1470 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5827658194 9663676416 :=
  path (face J) hinv route1470 (by decide +kernel)

/-- n = 5059155 (mod 8388608): B = 5828146642 (mod 9663676416), clock 30, endpoint 77884211 + 129140163 z. -/
def route1471 : Chain :=
  ⟨⟨5828146642, 9663676416⟩, 30, [], 30⟩

theorem line1471 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5828146642 9663676416 :=
  path (face J) hinv route1471 (by decide +kernel)

/-- n = 5059245 (mod 8388608): B = 5828250322 (mod 9663676416), clock 30, endpoint 77885597 + 129140163 z. -/
def route1472 : Chain :=
  ⟨⟨5828250322, 9663676416⟩, 30, [], 30⟩

theorem line1472 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5828250322 9663676416 :=
  path (face J) hinv route1472 (by decide +kernel)

/-- n = 5059687 (mod 8388608): B = 5828759506 (mod 9663676416), clock 30, endpoint 77892401 + 129140163 z. -/
def route1473 : Chain :=
  ⟨⟨5828759506, 9663676416⟩, 30, [], 30⟩

theorem line1473 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5828759506 9663676416 :=
  path (face J) hinv route1473 (by decide +kernel)

/-- n = 5059875 (mod 8388608): B = 5828976082 (mod 9663676416), clock 30, endpoint 2103172958 + 3486784401 z. -/
def route1474 : Chain :=
  ⟨⟨5828976082, 9663676416⟩, 30, [], 30⟩

theorem line1474 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5828976082 9663676416 :=
  path (face J) hinv route1474 (by decide +kernel)

/-- n = 5060262 (mod 8388608): B = 5829421906 (mod 9663676416), clock 30, endpoint 233703758 + 387420489 z. -/
def route1475 : Chain :=
  ⟨⟨5829421906, 9663676416⟩, 30, [], 30⟩

theorem line1475 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5829421906 9663676416 :=
  path (face J) hinv route1475 (by decide +kernel)

/-- n = 5060271 (mod 8388608): B = 5829432274 (mod 9663676416), clock 30, endpoint 77901392 + 129140163 z. -/
def route1476 : Chain :=
  ⟨⟨5829432274, 9663676416⟩, 30, [], 30⟩

theorem line1476 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5829432274 9663676416 :=
  path (face J) hinv route1476 (by decide +kernel)

/-- n = 5060403 (mod 8388608): B = 5829584338 (mod 9663676416), clock 30, endpoint 2103392423 + 3486784401 z. -/
def route1477 : Chain :=
  ⟨⟨5829584338, 9663676416⟩, 30, [], 30⟩

theorem line1477 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5829584338 9663676416 :=
  path (face J) hinv route1477 (by decide +kernel)

/-- n = 5060409 (mod 8388608): B = 5829591250 (mod 9663676416), clock 30, endpoint 77903516 + 129140163 z. -/
def route1478 : Chain :=
  ⟨⟨5829591250, 9663676416⟩, 30, [], 30⟩

theorem line1478 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5829591250 9663676416 :=
  path (face J) hinv route1478 (by decide +kernel)

/-- n = 5060416 (mod 8388608): B = 5829599314 (mod 9663676416), clock 30, endpoint 701132609 + 1162261467 z. -/
def route1479 : Chain :=
  ⟨⟨5829599314, 9663676416⟩, 30, [], 30⟩

theorem line1479 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5829599314 9663676416 :=
  path (face J) hinv route1479 (by decide +kernel)

/-- n = 5060523 (mod 8388608): B = 5829722578 (mod 9663676416), clock 30, endpoint 77905271 + 129140163 z. -/
def route1480 : Chain :=
  ⟨⟨5829722578, 9663676416⟩, 30, [], 30⟩

theorem line1480 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5829722578 9663676416 :=
  path (face J) hinv route1480 (by decide +kernel)

/-- n = 5060819 (mod 8388608): B = 5830063570 (mod 9663676416), clock 30, endpoint 25969943 + 43046721 z. -/
def route1481 : Chain :=
  ⟨⟨5830063570, 9663676416⟩, 30, [], 30⟩

theorem line1481 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5830063570 9663676416 :=
  path (face J) hinv route1481 (by decide +kernel)

/-- n = 5060910 (mod 8388608): B = 5830168402 (mod 9663676416), clock 30, endpoint 701201054 + 1162261467 z. -/
def route1482 : Chain :=
  ⟨⟨5830168402, 9663676416⟩, 30, [], 30⟩

theorem line1482 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5830168402 9663676416 :=
  path (face J) hinv route1482 (by decide +kernel)

/-- n = 5061528 (mod 8388608): B = 5830880338 (mod 9663676416), clock 30, endpoint 701286680 + 1162261467 z. -/
def route1483 : Chain :=
  ⟨⟨5830880338, 9663676416⟩, 30, [], 30⟩

theorem line1483 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5830880338 9663676416 :=
  path (face J) hinv route1483 (by decide +kernel)

/-- n = 5061566 (mod 8388608): B = 5830924114 (mod 9663676416), clock 30, endpoint 701291945 + 1162261467 z. -/
def route1484 : Chain :=
  ⟨⟨5830924114, 9663676416⟩, 30, [], 30⟩

theorem line1484 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5830924114 9663676416 :=
  path (face J) hinv route1484 (by decide +kernel)

/-- n = 5061845 (mod 8388608): B = 5831245522 (mod 9663676416), clock 30, endpoint 25975208 + 43046721 z. -/
def route1485 : Chain :=
  ⟨⟨5831245522, 9663676416⟩, 30, [], 30⟩

theorem line1485 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5831245522 9663676416 :=
  path (face J) hinv route1485 (by decide +kernel)

/-- n = 5061987 (mod 8388608): B = 5831409106 (mod 9663676416), clock 30, endpoint 25975937 + 43046721 z. -/
def route1486 : Chain :=
  ⟨⟨5831409106, 9663676416⟩, 30, [], 30⟩

theorem line1486 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5831409106 9663676416 :=
  path (face J) hinv route1486 (by decide +kernel)

/-- n = 5062366 (mod 8388608): B = 5831845714 (mod 9663676416), clock 30, endpoint 233800931 + 387420489 z. -/
def route1487 : Chain :=
  ⟨⟨5831845714, 9663676416⟩, 30, [], 30⟩

theorem line1487 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5831845714 9663676416 :=
  path (face J) hinv route1487 (by decide +kernel)

/-- n = 5062398 (mod 8388608): B = 5831882578 (mod 9663676416), clock 30, endpoint 233802407 + 387420489 z. -/
def route1488 : Chain :=
  ⟨⟨5831882578, 9663676416⟩, 30, [], 30⟩

theorem line1488 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5831882578 9663676416 :=
  path (face J) hinv route1488 (by decide +kernel)

/-- n = 5062423 (mod 8388608): B = 5831911378 (mod 9663676416), clock 30, endpoint 77934521 + 129140163 z. -/
def route1489 : Chain :=
  ⟨⟨5831911378, 9663676416⟩, 30, [], 30⟩

theorem line1489 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5831911378 9663676416 :=
  path (face J) hinv route1489 (by decide +kernel)

/-- n = 5063006 (mod 8388608): B = 5832582994 (mod 9663676416), clock 30, endpoint 233830487 + 387420489 z. -/
def route1490 : Chain :=
  ⟨⟨5832582994, 9663676416⟩, 30, [], 30⟩

theorem line1490 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5832582994 9663676416 :=
  path (face J) hinv route1490 (by decide +kernel)

/-- n = 5063044 (mod 8388608): B = 5832626770 (mod 9663676416), clock 30, endpoint 233832242 + 387420489 z. -/
def route1491 : Chain :=
  ⟨⟨5832626770, 9663676416⟩, 30, [], 30⟩

theorem line1491 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5832626770 9663676416 :=
  path (face J) hinv route1491 (by decide +kernel)

/-- n = 5063086 (mod 8388608): B = 5832675154 (mod 9663676416), clock 30, endpoint 701502545 + 1162261467 z. -/
def route1492 : Chain :=
  ⟨⟨5832675154, 9663676416⟩, 30, [], 30⟩

theorem line1492 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5832675154 9663676416 :=
  path (face J) hinv route1492 (by decide +kernel)

/-- n = 5063238 (mod 8388608): B = 5832850258 (mod 9663676416), clock 30, endpoint 701523605 + 1162261467 z. -/
def route1493 : Chain :=
  ⟨⟨5832850258, 9663676416⟩, 30, [], 30⟩

theorem line1493 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5832850258 9663676416 :=
  path (face J) hinv route1493 (by decide +kernel)

/-- n = 5063325 (mod 8388608): B = 5832950482 (mod 9663676416), clock 30, endpoint 233845220 + 387420489 z. -/
def route1494 : Chain :=
  ⟨⟨5832950482, 9663676416⟩, 30, [], 30⟩

theorem line1494 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5832950482 9663676416 :=
  path (face J) hinv route1494 (by decide +kernel)

/-- n = 5063462 (mod 8388608): B = 5833108306 (mod 9663676416), clock 30, endpoint 233851547 + 387420489 z. -/
def route1495 : Chain :=
  ⟨⟨5833108306, 9663676416⟩, 30, [], 30⟩

theorem line1495 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5833108306 9663676416 :=
  path (face J) hinv route1495 (by decide +kernel)

/-- n = 5063603 (mod 8388608): B = 5833270738 (mod 9663676416), clock 30, endpoint 701574176 + 1162261467 z. -/
def route1496 : Chain :=
  ⟨⟨5833270738, 9663676416⟩, 30, [], 30⟩

theorem line1496 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5833270738 9663676416 :=
  path (face J) hinv route1496 (by decide +kernel)

/-- n = 5064543 (mod 8388608): B = 5834353618 (mod 9663676416), clock 30, endpoint 701704415 + 1162261467 z. -/
def route1497 : Chain :=
  ⟨⟨5834353618, 9663676416⟩, 30, [], 30⟩

theorem line1497 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5834353618 9663676416 :=
  path (face J) hinv route1497 (by decide +kernel)

/-- n = 5065880 (mod 8388608): B = 5835893842 (mod 9663676416), clock 30, endpoint 701889659 + 1162261467 z. -/
def route1498 : Chain :=
  ⟨⟨5835893842, 9663676416⟩, 30, [], 30⟩

theorem line1498 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5835893842 9663676416 :=
  path (face J) hinv route1498 (by decide +kernel)

/-- n = 5066133 (mod 8388608): B = 5836185298 (mod 9663676416), clock 30, endpoint 25997213 + 43046721 z. -/
def route1499 : Chain :=
  ⟨⟨5836185298, 9663676416⟩, 30, [], 30⟩

theorem line1499 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5836185298 9663676416 :=
  path (face J) hinv route1499 (by decide +kernel)

/-- n = 5066183 (mod 8388608): B = 5836242898 (mod 9663676416), clock 30, endpoint 233977214 + 387420489 z. -/
def route1500 : Chain :=
  ⟨⟨5836242898, 9663676416⟩, 30, [], 30⟩

theorem line1500 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5836242898 9663676416 :=
  path (face J) hinv route1500 (by decide +kernel)

/-- n = 5066238 (mod 8388608): B = 5836306258 (mod 9663676416), clock 30, endpoint 701939261 + 1162261467 z. -/
def route1501 : Chain :=
  ⟨⟨5836306258, 9663676416⟩, 30, [], 30⟩

theorem line1501 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5836306258 9663676416 :=
  path (face J) hinv route1501 (by decide +kernel)

/-- n = 5066638 (mod 8388608): B = 5836767058 (mod 9663676416), clock 30, endpoint 2105984045 + 3486784401 z. -/
def route1502 : Chain :=
  ⟨⟨5836767058, 9663676416⟩, 30, [], 30⟩

theorem line1502 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5836767058 9663676416 :=
  path (face J) hinv route1502 (by decide +kernel)

/-- n = 5066708 (mod 8388608): B = 5836847698 (mod 9663676416), clock 30, endpoint 2106013142 + 3486784401 z. -/
def route1503 : Chain :=
  ⟨⟨5836847698, 9663676416⟩, 30, [], 30⟩

theorem line1503 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5836847698 9663676416 :=
  path (face J) hinv route1503 (by decide +kernel)

/-- n = 5067458 (mod 8388608): B = 5837711698 (mod 9663676416), clock 30, endpoint 2106324884 + 3486784401 z. -/
def route1504 : Chain :=
  ⟨⟨5837711698, 9663676416⟩, 30, [], 30⟩

theorem line1504 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5837711698 9663676416 :=
  path (face J) hinv route1504 (by decide +kernel)

/-- n = 5067810 (mod 8388608): B = 5838117202 (mod 9663676416), clock 30, endpoint 2106471197 + 3486784401 z. -/
def route1505 : Chain :=
  ⟨⟨5838117202, 9663676416⟩, 30, [], 30⟩

theorem line1505 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5838117202 9663676416 :=
  path (face J) hinv route1505 (by decide +kernel)

/-- n = 5069033 (mod 8388608): B = 5839526098 (mod 9663676416), clock 30, endpoint 234108839 + 387420489 z. -/
def route1506 : Chain :=
  ⟨⟨5839526098, 9663676416⟩, 30, [], 30⟩

theorem line1506 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5839526098 9663676416 :=
  path (face J) hinv route1506 (by decide +kernel)

/-- n = 5069406 (mod 8388608): B = 5839955794 (mod 9663676416), clock 30, endpoint 2107134587 + 3486784401 z. -/
def route1507 : Chain :=
  ⟨⟨5839955794, 9663676416⟩, 30, [], 30⟩

theorem line1507 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5839955794 9663676416 :=
  path (face J) hinv route1507 (by decide +kernel)

/-- n = 5069535 (mod 8388608): B = 5840104402 (mod 9663676416), clock 30, endpoint 234132023 + 387420489 z. -/
def route1508 : Chain :=
  ⟨⟨5840104402, 9663676416⟩, 30, [], 30⟩

theorem line1508 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5840104402 9663676416 :=
  path (face J) hinv route1508 (by decide +kernel)

/-- n = 5070287 (mod 8388608): B = 5840970706 (mod 9663676416), clock 30, endpoint 234166754 + 387420489 z. -/
def route1509 : Chain :=
  ⟨⟨5840970706, 9663676416⟩, 30, [], 30⟩

theorem line1509 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5840970706 9663676416 :=
  path (face J) hinv route1509 (by decide +kernel)

/-- n = 5070322 (mod 8388608): B = 5841011026 (mod 9663676416), clock 30, endpoint 702505109 + 1162261467 z. -/
def route1510 : Chain :=
  ⟨⟨5841011026, 9663676416⟩, 30, [], 30⟩

theorem line1510 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5841011026 9663676416 :=
  path (face J) hinv route1510 (by decide +kernel)

/-- n = 5070375 (mod 8388608): B = 5841072082 (mod 9663676416), clock 30, endpoint 702512453 + 1162261467 z. -/
def route1511 : Chain :=
  ⟨⟨5841072082, 9663676416⟩, 30, [], 30⟩

theorem line1511 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5841072082 9663676416 :=
  path (face J) hinv route1511 (by decide +kernel)

/-- n = 5070983 (mod 8388608): B = 5841772498 (mod 9663676416), clock 30, endpoint 702596693 + 1162261467 z. -/
def route1512 : Chain :=
  ⟨⟨5841772498, 9663676416⟩, 30, [], 30⟩

theorem line1512 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5841772498 9663676416 :=
  path (face J) hinv route1512 (by decide +kernel)

/-- n = 5071221 (mod 8388608): B = 5842046674 (mod 9663676416), clock 30, endpoint 26023322 + 43046721 z. -/
def route1513 : Chain :=
  ⟨⟨5842046674, 9663676416⟩, 30, [], 30⟩

theorem line1513 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5842046674 9663676416 :=
  path (face J) hinv route1513 (by decide +kernel)

/-- n = 5071283 (mod 8388608): B = 5842118098 (mod 9663676416), clock 30, endpoint 234212753 + 387420489 z. -/
def route1514 : Chain :=
  ⟨⟨5842118098, 9663676416⟩, 30, [], 30⟩

theorem line1514 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5842118098 9663676416 :=
  path (face J) hinv route1514 (by decide +kernel)

/-- n = 5071314 (mod 8388608): B = 5842153810 (mod 9663676416), clock 30, endpoint 2107927658 + 3486784401 z. -/
def route1515 : Chain :=
  ⟨⟨5842153810, 9663676416⟩, 30, [], 30⟩

theorem line1515 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5842153810 9663676416 :=
  path (face J) hinv route1515 (by decide +kernel)

/-- n = 5071572 (mod 8388608): B = 5842451026 (mod 9663676416), clock 30, endpoint 234226100 + 387420489 z. -/
def route1516 : Chain :=
  ⟨⟨5842451026, 9663676416⟩, 30, [], 30⟩

theorem line1516 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5842451026 9663676416 :=
  path (face J) hinv route1516 (by decide +kernel)

/-- n = 5071762 (mod 8388608): B = 5842669906 (mod 9663676416), clock 30, endpoint 234234875 + 387420489 z. -/
def route1517 : Chain :=
  ⟨⟨5842669906, 9663676416⟩, 30, [], 30⟩

theorem line1517 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5842669906 9663676416 :=
  path (face J) hinv route1517 (by decide +kernel)

/-- n = 5071857 (mod 8388608): B = 5842779346 (mod 9663676416), clock 30, endpoint 702717788 + 1162261467 z. -/
def route1518 : Chain :=
  ⟨⟨5842779346, 9663676416⟩, 30, [], 30⟩

theorem line1518 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5842779346 9663676416 :=
  path (face J) hinv route1518 (by decide +kernel)

/-- n = 5071878 (mod 8388608): B = 5842803538 (mod 9663676416), clock 30, endpoint 78080078 + 129140163 z. -/
def route1519 : Chain :=
  ⟨⟨5842803538, 9663676416⟩, 30, [], 30⟩

theorem line1519 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5842803538 9663676416 :=
  path (face J) hinv route1519 (by decide +kernel)

/-- n = 5072487 (mod 8388608): B = 5843505106 (mod 9663676416), clock 30, endpoint 2108415224 + 3486784401 z. -/
def route1520 : Chain :=
  ⟨⟨5843505106, 9663676416⟩, 30, [], 30⟩

theorem line1520 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5843505106 9663676416 :=
  path (face J) hinv route1520 (by decide +kernel)

/-- n = 5073003 (mod 8388608): B = 5844099538 (mod 9663676416), clock 30, endpoint 26032466 + 43046721 z. -/
def route1521 : Chain :=
  ⟨⟨5844099538, 9663676416⟩, 30, [], 30⟩

theorem line1521 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5844099538 9663676416 :=
  path (face J) hinv route1521 (by decide +kernel)

/-- n = 5074130 (mod 8388608): B = 5845397842 (mod 9663676416), clock 30, endpoint 6327294446 + 10460353203 z. -/
def route1522 : Chain :=
  ⟨⟨5845397842, 9663676416⟩, 30, [], 30⟩

theorem line1522 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5845397842 9663676416 :=
  path (face J) hinv route1522 (by decide +kernel)

/-- n = 5074707 (mod 8388608): B = 5846062546 (mod 9663676416), clock 30, endpoint 703112663 + 1162261467 z. -/
def route1523 : Chain :=
  ⟨⟨5846062546, 9663676416⟩, 30, [], 30⟩

theorem line1523 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5846062546 9663676416 :=
  path (face J) hinv route1523 (by decide +kernel)

/-- n = 5075569 (mod 8388608): B = 5847055570 (mod 9663676416), clock 30, endpoint 703232093 + 1162261467 z. -/
def route1524 : Chain :=
  ⟨⟨5847055570, 9663676416⟩, 30, [], 30⟩

theorem line1524 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5847055570 9663676416 :=
  path (face J) hinv route1524 (by decide +kernel)

/-- n = 5075638 (mod 8388608): B = 5847135058 (mod 9663676416), clock 30, endpoint 234413885 + 387420489 z. -/
def route1525 : Chain :=
  ⟨⟨5847135058, 9663676416⟩, 30, [], 30⟩

theorem line1525 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5847135058 9663676416 :=
  path (face J) hinv route1525 (by decide +kernel)

/-- n = 5076127 (mod 8388608): B = 5847698386 (mod 9663676416), clock 30, endpoint 78145490 + 129140163 z. -/
def route1526 : Chain :=
  ⟨⟨5847698386, 9663676416⟩, 30, [], 30⟩

theorem line1526 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5847698386 9663676416 :=
  path (face J) hinv route1526 (by decide +kernel)

/-- n = 5076376 (mod 8388608): B = 5847985234 (mod 9663676416), clock 30, endpoint 2110031714 + 3486784401 z. -/
def route1527 : Chain :=
  ⟨⟨5847985234, 9663676416⟩, 30, [], 30⟩

theorem line1527 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5847985234 9663676416 :=
  path (face J) hinv route1527 (by decide +kernel)

/-- n = 5076421 (mod 8388608): B = 5848037074 (mod 9663676416), clock 30, endpoint 234450047 + 387420489 z. -/
def route1528 : Chain :=
  ⟨⟨5848037074, 9663676416⟩, 30, [], 30⟩

theorem line1528 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5848037074 9663676416 :=
  path (face J) hinv route1528 (by decide +kernel)

/-- n = 5076672 (mod 8388608): B = 5848326226 (mod 9663676416), clock 30, endpoint 234461639 + 387420489 z. -/
def route1529 : Chain :=
  ⟨⟨5848326226, 9663676416⟩, 30, [], 30⟩

theorem line1529 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5848326226 9663676416 :=
  path (face J) hinv route1529 (by decide +kernel)

/-- n = 5077165 (mod 8388608): B = 5848894162 (mod 9663676416), clock 30, endpoint 234484409 + 387420489 z. -/
def route1530 : Chain :=
  ⟨⟨5848894162, 9663676416⟩, 30, [], 30⟩

theorem line1530 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5848894162 9663676416 :=
  path (face J) hinv route1530 (by decide +kernel)

/-- n = 5077280 (mod 8388608): B = 5849026642 (mod 9663676416), clock 30, endpoint 234489719 + 387420489 z. -/
def route1531 : Chain :=
  ⟨⟨5849026642, 9663676416⟩, 30, [], 30⟩

theorem line1531 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5849026642 9663676416 :=
  path (face J) hinv route1531 (by decide +kernel)

/-- n = 5077322 (mod 8388608): B = 5849075026 (mod 9663676416), clock 30, endpoint 703474976 + 1162261467 z. -/
def route1532 : Chain :=
  ⟨⟨5849075026, 9663676416⟩, 30, [], 30⟩

theorem line1532 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5849075026 9663676416 :=
  path (face J) hinv route1532 (by decide +kernel)

/-- n = 5077381 (mod 8388608): B = 5849142994 (mod 9663676416), clock 30, endpoint 78164795 + 129140163 z. -/
def route1533 : Chain :=
  ⟨⟨5849142994, 9663676416⟩, 30, [], 30⟩

theorem line1533 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5849142994 9663676416 :=
  path (face J) hinv route1533 (by decide +kernel)

/-- n = 5077386 (mod 8388608): B = 5849148754 (mod 9663676416), clock 30, endpoint 234494615 + 387420489 z. -/
def route1534 : Chain :=
  ⟨⟨5849148754, 9663676416⟩, 30, [], 30⟩

theorem line1534 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5849148754 9663676416 :=
  path (face J) hinv route1534 (by decide +kernel)

/-- n = 5077607 (mod 8388608): B = 5849403346 (mod 9663676416), clock 30, endpoint 2110543391 + 3486784401 z. -/
def route1535 : Chain :=
  ⟨⟨5849403346, 9663676416⟩, 30, [], 30⟩

theorem line1535 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5849403346 9663676416 :=
  path (face J) hinv route1535 (by decide +kernel)

/-- n = 5077799 (mod 8388608): B = 5849624530 (mod 9663676416), clock 30, endpoint 2110623194 + 3486784401 z. -/
def route1536 : Chain :=
  ⟨⟨5849624530, 9663676416⟩, 30, [], 30⟩

theorem line1536 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5849624530 9663676416 :=
  path (face J) hinv route1536 (by decide +kernel)

/-- n = 5078070 (mod 8388608): B = 5849936722 (mod 9663676416), clock 30, endpoint 234526205 + 387420489 z. -/
def route1537 : Chain :=
  ⟨⟨5849936722, 9663676416⟩, 30, [], 30⟩

theorem line1537 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5849936722 9663676416 :=
  path (face J) hinv route1537 (by decide +kernel)

/-- n = 5078108 (mod 8388608): B = 5849980498 (mod 9663676416), clock 30, endpoint 234527960 + 387420489 z. -/
def route1538 : Chain :=
  ⟨⟨5849980498, 9663676416⟩, 30, [], 30⟩

theorem line1538 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5849980498 9663676416 :=
  path (face J) hinv route1538 (by decide +kernel)

/-- n = 5078419 (mod 8388608): B = 5850338770 (mod 9663676416), clock 30, endpoint 234542324 + 387420489 z. -/
def route1539 : Chain :=
  ⟨⟨5850338770, 9663676416⟩, 30, [], 30⟩

theorem line1539 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5850338770 9663676416 :=
  path (face J) hinv route1539 (by decide +kernel)

/-- n = 5078469 (mod 8388608): B = 5850396370 (mod 9663676416), clock 30, endpoint 703633898 + 1162261467 z. -/
def route1540 : Chain :=
  ⟨⟨5850396370, 9663676416⟩, 30, [], 30⟩

theorem line1540 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5850396370 9663676416 :=
  path (face J) hinv route1540 (by decide +kernel)

/-- n = 5078703 (mod 8388608): B = 5850665938 (mod 9663676416), clock 30, endpoint 26061716 + 43046721 z. -/
def route1541 : Chain :=
  ⟨⟨5850665938, 9663676416⟩, 30, [], 30⟩

theorem line1541 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5850665938 9663676416 :=
  path (face J) hinv route1541 (by decide +kernel)

/-- n = 5078838 (mod 8388608): B = 5850821458 (mod 9663676416), clock 30, endpoint 234561674 + 387420489 z. -/
def route1542 : Chain :=
  ⟨⟨5850821458, 9663676416⟩, 30, [], 30⟩

theorem line1542 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5850821458 9663676416 :=
  path (face J) hinv route1542 (by decide +kernel)

/-- n = 5078863 (mod 8388608): B = 5850850258 (mod 9663676416), clock 30, endpoint 78187610 + 129140163 z. -/
def route1543 : Chain :=
  ⟨⟨5850850258, 9663676416⟩, 30, [], 30⟩

theorem line1543 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5850850258 9663676416 :=
  path (face J) hinv route1543 (by decide +kernel)

/-- n = 5079032 (mod 8388608): B = 5851044946 (mod 9663676416), clock 30, endpoint 703711901 + 1162261467 z. -/
def route1544 : Chain :=
  ⟨⟨5851044946, 9663676416⟩, 30, [], 30⟩

theorem line1544 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5851044946 9663676416 :=
  path (face J) hinv route1544 (by decide +kernel)

/-- n = 5079359 (mod 8388608): B = 5851421650 (mod 9663676416), clock 30, endpoint 703757207 + 1162261467 z. -/
def route1545 : Chain :=
  ⟨⟨5851421650, 9663676416⟩, 30, [], 30⟩

theorem line1545 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5851421650 9663676416 :=
  path (face J) hinv route1545 (by decide +kernel)

/-- n = 5079591 (mod 8388608): B = 5851688914 (mod 9663676416), clock 30, endpoint 2111368052 + 3486784401 z. -/
def route1546 : Chain :=
  ⟨⟨5851688914, 9663676416⟩, 30, [], 30⟩

theorem line1546 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5851688914 9663676416 :=
  path (face J) hinv route1546 (by decide +kernel)

/-- n = 5079662 (mod 8388608): B = 5851770706 (mod 9663676416), clock 30, endpoint 2111397563 + 3486784401 z. -/
def route1547 : Chain :=
  ⟨⟨5851770706, 9663676416⟩, 30, [], 30⟩

theorem line1547 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5851770706 9663676416 :=
  path (face J) hinv route1547 (by decide +kernel)

/-- n = 5079746 (mod 8388608): B = 5851867474 (mod 9663676416), clock 30, endpoint 703810826 + 1162261467 z. -/
def route1548 : Chain :=
  ⟨⟨5851867474, 9663676416⟩, 30, [], 30⟩

theorem line1548 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5851867474 9663676416 :=
  path (face J) hinv route1548 (by decide +kernel)

/-- n = 5079815 (mod 8388608): B = 5851946962 (mod 9663676416), clock 30, endpoint 703820387 + 1162261467 z. -/
def route1549 : Chain :=
  ⟨⟨5851946962, 9663676416⟩, 30, [], 30⟩

theorem line1549 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5851946962 9663676416 :=
  path (face J) hinv route1549 (by decide +kernel)

/-- n = 5079864 (mod 8388608): B = 5852003410 (mod 9663676416), clock 30, endpoint 234609059 + 387420489 z. -/
def route1550 : Chain :=
  ⟨⟨5852003410, 9663676416⟩, 30, [], 30⟩

theorem line1550 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5852003410 9663676416 :=
  path (face J) hinv route1550 (by decide +kernel)

/-- n = 5080305 (mod 8388608): B = 5852511442 (mod 9663676416), clock 30, endpoint 234629426 + 387420489 z. -/
def route1551 : Chain :=
  ⟨⟨5852511442, 9663676416⟩, 30, [], 30⟩

theorem line1551 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5852511442 9663676416 :=
  path (face J) hinv route1551 (by decide +kernel)

/-- n = 5080423 (mod 8388608): B = 5852647378 (mod 9663676416), clock 30, endpoint 703904627 + 1162261467 z. -/
def route1552 : Chain :=
  ⟨⟨5852647378, 9663676416⟩, 30, [], 30⟩

theorem line1552 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5852647378 9663676416 :=
  path (face J) hinv route1552 (by decide +kernel)

/-- n = 5080542 (mod 8388608): B = 5852784466 (mod 9663676416), clock 30, endpoint 78213458 + 129140163 z. -/
def route1553 : Chain :=
  ⟨⟨5852784466, 9663676416⟩, 30, [], 30⟩

theorem line1553 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5852784466 9663676416 :=
  path (face J) hinv route1553 (by decide +kernel)

/-- n = 5081136 (mod 8388608): B = 5853468754 (mod 9663676416), clock 30, endpoint 78222602 + 129140163 z. -/
def route1554 : Chain :=
  ⟨⟨5853468754, 9663676416⟩, 30, [], 30⟩

theorem line1554 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5853468754 9663676416 :=
  path (face J) hinv route1554 (by decide +kernel)

/-- n = 5081559 (mod 8388608): B = 5853956050 (mod 9663676416), clock 30, endpoint 234687341 + 387420489 z. -/
def route1555 : Chain :=
  ⟨⟨5853956050, 9663676416⟩, 30, [], 30⟩

theorem line1555 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5853956050 9663676416 :=
  path (face J) hinv route1555 (by decide +kernel)

/-- n = 5081654 (mod 8388608): B = 5854065490 (mod 9663676416), clock 30, endpoint 704075186 + 1162261467 z. -/
def route1556 : Chain :=
  ⟨⟨5854065490, 9663676416⟩, 30, [], 30⟩

theorem line1556 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5854065490 9663676416 :=
  path (face J) hinv route1556 (by decide +kernel)

/-- n = 5081965 (mod 8388608): B = 5854423762 (mod 9663676416), clock 30, endpoint 26078456 + 43046721 z. -/
def route1557 : Chain :=
  ⟨⟨5854423762, 9663676416⟩, 30, [], 30⟩

theorem line1557 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5854423762 9663676416 :=
  path (face J) hinv route1557 (by decide +kernel)

/-- n = 5082238 (mod 8388608): B = 5854738258 (mod 9663676416), clock 30, endpoint 78239567 + 129140163 z. -/
def route1558 : Chain :=
  ⟨⟨5854738258, 9663676416⟩, 30, [], 30⟩

theorem line1558 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5854738258 9663676416 :=
  path (face J) hinv route1558 (by decide +kernel)

/-- n = 5082578 (mod 8388608): B = 5855129938 (mod 9663676416), clock 30, endpoint 2112609620 + 3486784401 z. -/
def route1559 : Chain :=
  ⟨⟨5855129938, 9663676416⟩, 30, [], 30⟩

theorem line1559 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5855129938 9663676416 :=
  path (face J) hinv route1559 (by decide +kernel)

/-- n = 5083010 (mod 8388608): B = 5855627602 (mod 9663676416), clock 30, endpoint 704263061 + 1162261467 z. -/
def route1560 : Chain :=
  ⟨⟨5855627602, 9663676416⟩, 30, [], 30⟩

theorem line1560 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5855627602 9663676416 :=
  path (face J) hinv route1560 (by decide +kernel)

/-- n = 5083262 (mod 8388608): B = 5855917906 (mod 9663676416), clock 30, endpoint 2112893930 + 3486784401 z. -/
def route1561 : Chain :=
  ⟨⟨5855917906, 9663676416⟩, 30, [], 30⟩

theorem line1561 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5855917906 9663676416 :=
  path (face J) hinv route1561 (by decide +kernel)

/-- n = 5083801 (mod 8388608): B = 5856538834 (mod 9663676416), clock 30, endpoint 234790886 + 387420489 z. -/
def route1562 : Chain :=
  ⟨⟨5856538834, 9663676416⟩, 30, [], 30⟩

theorem line1562 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5856538834 9663676416 :=
  path (face J) hinv route1562 (by decide +kernel)

/-- n = 5083858 (mod 8388608): B = 5856604498 (mod 9663676416), clock 30, endpoint 6339424979 + 10460353203 z. -/
def route1563 : Chain :=
  ⟨⟨5856604498, 9663676416⟩, 30, [], 30⟩

theorem line1563 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5856604498 9663676416 :=
  path (face J) hinv route1563 (by decide +kernel)

/-- n = 5084214 (mod 8388608): B = 5857014610 (mod 9663676416), clock 30, endpoint 78269987 + 129140163 z. -/
def route1564 : Chain :=
  ⟨⟨5857014610, 9663676416⟩, 30, [], 30⟩

theorem line1564 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5857014610 9663676416 :=
  path (face J) hinv route1564 (by decide +kernel)

/-- n = 5085041 (mod 8388608): B = 5857967314 (mod 9663676416), clock 30, endpoint 704544461 + 1162261467 z. -/
def route1565 : Chain :=
  ⟨⟨5857967314, 9663676416⟩, 30, [], 30⟩

theorem line1565 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5857967314 9663676416 :=
  path (face J) hinv route1565 (by decide +kernel)

/-- n = 5085937 (mod 8388608): B = 5858999506 (mod 9663676416), clock 30, endpoint 234889535 + 387420489 z. -/
def route1566 : Chain :=
  ⟨⟨5858999506, 9663676416⟩, 30, [], 30⟩

theorem line1566 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5858999506 9663676416 :=
  path (face J) hinv route1566 (by decide +kernel)

/-- n = 5086154 (mod 8388608): B = 5859249490 (mod 9663676416), clock 30, endpoint 704698670 + 1162261467 z. -/
def route1567 : Chain :=
  ⟨⟨5859249490, 9663676416⟩, 30, [], 30⟩

theorem line1567 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5859249490 9663676416 :=
  path (face J) hinv route1567 (by decide +kernel)

/-- n = 5086214 (mod 8388608): B = 5859318610 (mod 9663676416), clock 30, endpoint 704706986 + 1162261467 z. -/
def route1568 : Chain :=
  ⟨⟨5859318610, 9663676416⟩, 30, [], 30⟩

theorem line1568 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5859318610 9663676416 :=
  path (face J) hinv route1568 (by decide +kernel)

/-- n = 5087077 (mod 8388608): B = 5860312786 (mod 9663676416), clock 30, endpoint 234942185 + 387420489 z. -/
def route1569 : Chain :=
  ⟨⟨5860312786, 9663676416⟩, 30, [], 30⟩

theorem line1569 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5860312786 9663676416 :=
  path (face J) hinv route1569 (by decide +kernel)

/-- n = 5087145 (mod 8388608): B = 5860391122 (mod 9663676416), clock 30, endpoint 234945326 + 387420489 z. -/
def route1570 : Chain :=
  ⟨⟨5860391122, 9663676416⟩, 30, [], 30⟩

theorem line1570 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5860391122 9663676416 :=
  path (face J) hinv route1570 (by decide +kernel)

/-- n = 5087218 (mod 8388608): B = 5860475218 (mod 9663676416), clock 30, endpoint 704846090 + 1162261467 z. -/
def route1571 : Chain :=
  ⟨⟨5860475218, 9663676416⟩, 30, [], 30⟩

theorem line1571 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5860475218 9663676416 :=
  path (face J) hinv route1571 (by decide +kernel)

/-- n = 5087373 (mod 8388608): B = 5860653778 (mod 9663676416), clock 30, endpoint 234955856 + 387420489 z. -/
def route1572 : Chain :=
  ⟨⟨5860653778, 9663676416⟩, 30, [], 30⟩

theorem line1572 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5860653778 9663676416 :=
  path (face J) hinv route1572 (by decide +kernel)

/-- n = 5088050 (mod 8388608): B = 5861433682 (mod 9663676416), clock 30, endpoint 234987122 + 387420489 z. -/
def route1573 : Chain :=
  ⟨⟨5861433682, 9663676416⟩, 30, [], 30⟩

theorem line1573 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5861433682 9663676416 :=
  path (face J) hinv route1573 (by decide +kernel)

/-- n = 5088619 (mod 8388608): B = 5862089170 (mod 9663676416), clock 30, endpoint 705040202 + 1162261467 z. -/
def route1574 : Chain :=
  ⟨⟨5862089170, 9663676416⟩, 30, [], 30⟩

theorem line1574 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5862089170 9663676416 :=
  path (face J) hinv route1574 (by decide +kernel)

/-- n = 5088853 (mod 8388608): B = 5862358738 (mod 9663676416), clock 30, endpoint 235024208 + 387420489 z. -/
def route1575 : Chain :=
  ⟨⟨5862358738, 9663676416⟩, 30, [], 30⟩

theorem line1575 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5862358738 9663676416 :=
  path (face J) hinv route1575 (by decide +kernel)

/-- n = 5089147 (mod 8388608): B = 5862697426 (mod 9663676416), clock 30, endpoint 26115311 + 43046721 z. -/
def route1576 : Chain :=
  ⟨⟨5862697426, 9663676416⟩, 30, [], 30⟩

theorem line1576 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5862697426 9663676416 :=
  path (face J) hinv route1576 (by decide +kernel)

/-- n = 5089418 (mod 8388608): B = 5863009618 (mod 9663676416), clock 30, endpoint 235050302 + 387420489 z. -/
def route1577 : Chain :=
  ⟨⟨5863009618, 9663676416⟩, 30, [], 30⟩

theorem line1577 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5863009618 9663676416 :=
  path (face J) hinv route1577 (by decide +kernel)

/-- n = 5089883 (mod 8388608): B = 5863545298 (mod 9663676416), clock 30, endpoint 78357260 + 129140163 z. -/
def route1578 : Chain :=
  ⟨⟨5863545298, 9663676416⟩, 30, [], 30⟩

theorem line1578 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5863545298 9663676416 :=
  path (face J) hinv route1578 (by decide +kernel)

/-- n = 5090069 (mod 8388608): B = 5863759570 (mod 9663676416), clock 30, endpoint 235080368 + 387420489 z. -/
def route1579 : Chain :=
  ⟨⟨5863759570, 9663676416⟩, 30, [], 30⟩

theorem line1579 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5863759570 9663676416 :=
  path (face J) hinv route1579 (by decide +kernel)

/-- n = 5090211 (mod 8388608): B = 5863923154 (mod 9663676416), clock 30, endpoint 78362309 + 129140163 z. -/
def route1580 : Chain :=
  ⟨⟨5863923154, 9663676416⟩, 30, [], 30⟩

theorem line1580 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5863923154 9663676416 :=
  path (face J) hinv route1580 (by decide +kernel)

/-- n = 5090271 (mod 8388608): B = 5863992274 (mod 9663676416), clock 30, endpoint 705269090 + 1162261467 z. -/
def route1581 : Chain :=
  ⟨⟨5863992274, 9663676416⟩, 30, [], 30⟩

theorem line1581 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5863992274 9663676416 :=
  path (face J) hinv route1581 (by decide +kernel)

/-- n = 5090767 (mod 8388608): B = 5864563666 (mod 9663676416), clock 30, endpoint 705337814 + 1162261467 z. -/
def route1582 : Chain :=
  ⟨⟨5864563666, 9663676416⟩, 30, [], 30⟩

theorem line1582 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5864563666 9663676416 :=
  path (face J) hinv route1582 (by decide +kernel)

/-- n = 5090923 (mod 8388608): B = 5864743378 (mod 9663676416), clock 30, endpoint 78373271 + 129140163 z. -/
def route1583 : Chain :=
  ⟨⟨5864743378, 9663676416⟩, 30, [], 30⟩

theorem line1583 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5864743378 9663676416 :=
  path (face J) hinv route1583 (by decide +kernel)

/-- n = 5091113 (mod 8388608): B = 5864962258 (mod 9663676416), clock 30, endpoint 235128584 + 387420489 z. -/
def route1584 : Chain :=
  ⟨⟨5864962258, 9663676416⟩, 30, [], 30⟩

theorem line1584 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5864962258 9663676416 :=
  path (face J) hinv route1584 (by decide +kernel)

/-- n = 5091161 (mod 8388608): B = 5865017554 (mod 9663676416), clock 30, endpoint 78376934 + 129140163 z. -/
def route1585 : Chain :=
  ⟨⟨5865017554, 9663676416⟩, 30, [], 30⟩

theorem line1585 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5865017554 9663676416 :=
  path (face J) hinv route1585 (by decide +kernel)

/-- n = 5091173 (mod 8388608): B = 5865031378 (mod 9663676416), clock 30, endpoint 235131356 + 387420489 z. -/
def route1586 : Chain :=
  ⟨⟨5865031378, 9663676416⟩, 30, [], 30⟩

theorem line1586 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5865031378 9663676416 :=
  path (face J) hinv route1586 (by decide +kernel)

/-- n = 5091503 (mod 8388608): B = 5865411538 (mod 9663676416), clock 30, endpoint 78382199 + 129140163 z. -/
def route1587 : Chain :=
  ⟨⟨5865411538, 9663676416⟩, 30, [], 30⟩

theorem line1587 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5865411538 9663676416 :=
  path (face J) hinv route1587 (by decide +kernel)

/-- n = 5091769 (mod 8388608): B = 5865717970 (mod 9663676416), clock 30, endpoint 78386294 + 129140163 z. -/
def route1588 : Chain :=
  ⟨⟨5865717970, 9663676416⟩, 30, [], 30⟩

theorem line1588 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5865717970 9663676416 :=
  path (face J) hinv route1588 (by decide +kernel)

/-- n = 5092187 (mod 8388608): B = 5866199506 (mod 9663676416), clock 30, endpoint 78392729 + 129140163 z. -/
def route1589 : Chain :=
  ⟨⟨5866199506, 9663676416⟩, 30, [], 30⟩

theorem line1589 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5866199506 9663676416 :=
  path (face J) hinv route1589 (by decide +kernel)

/-- n = 5092313 (mod 8388608): B = 5866344658 (mod 9663676416), clock 30, endpoint 235184006 + 387420489 z. -/
def route1590 : Chain :=
  ⟨⟨5866344658, 9663676416⟩, 30, [], 30⟩

theorem line1590 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5866344658 9663676416 :=
  path (face J) hinv route1590 (by decide +kernel)

/-- n = 5092398 (mod 8388608): B = 5866442578 (mod 9663676416), clock 30, endpoint 2116691372 + 3486784401 z. -/
def route1591 : Chain :=
  ⟨⟨5866442578, 9663676416⟩, 30, [], 30⟩

theorem line1591 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5866442578 9663676416 :=
  path (face J) hinv route1591 (by decide +kernel)

/-- n = 5092840 (mod 8388608): B = 5866951762 (mod 9663676416), clock 30, endpoint 78402782 + 129140163 z. -/
def route1592 : Chain :=
  ⟨⟨5866951762, 9663676416⟩, 30, [], 30⟩

theorem line1592 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5866951762 9663676416 :=
  path (face J) hinv route1592 (by decide +kernel)

/-- n = 5092850 (mod 8388608): B = 5866963282 (mod 9663676416), clock 30, endpoint 705626417 + 1162261467 z. -/
def route1593 : Chain :=
  ⟨⟨5866963282, 9663676416⟩, 30, [], 30⟩

theorem line1593 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5866963282 9663676416 :=
  path (face J) hinv route1593 (by decide +kernel)

/-- n = 5093160 (mod 8388608): B = 5867320402 (mod 9663676416), clock 30, endpoint 26135903 + 43046721 z. -/
def route1594 : Chain :=
  ⟨⟨5867320402, 9663676416⟩, 30, [], 30⟩

theorem line1594 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5867320402 9663676416 :=
  path (face J) hinv route1594 (by decide +kernel)

/-- n = 5093682 (mod 8388608): B = 5867921746 (mod 9663676416), clock 30, endpoint 235247231 + 387420489 z. -/
def route1595 : Chain :=
  ⟨⟨5867921746, 9663676416⟩, 30, [], 30⟩

theorem line1595 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5867921746 9663676416 :=
  path (face J) hinv route1595 (by decide +kernel)

/-- n = 5093780 (mod 8388608): B = 5868034642 (mod 9663676416), clock 30, endpoint 705755270 + 1162261467 z. -/
def route1596 : Chain :=
  ⟨⟨5868034642, 9663676416⟩, 30, [], 30⟩

theorem line1596 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5868034642 9663676416 :=
  path (face J) hinv route1596 (by decide +kernel)

/-- n = 5093783 (mod 8388608): B = 5868038098 (mod 9663676416), clock 30, endpoint 2117267057 + 3486784401 z. -/
def route1597 : Chain :=
  ⟨⟨5868038098, 9663676416⟩, 30, [], 30⟩

theorem line1597 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5868038098 9663676416 :=
  path (face J) hinv route1597 (by decide +kernel)

/-- n = 5093980 (mod 8388608): B = 5868265042 (mod 9663676416), clock 30, endpoint 78420332 + 129140163 z. -/
def route1598 : Chain :=
  ⟨⟨5868265042, 9663676416⟩, 30, [], 30⟩

theorem line1598 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5868265042 9663676416 :=
  path (face J) hinv route1598 (by decide +kernel)

/-- n = 5094062 (mod 8388608): B = 5868359506 (mod 9663676416), clock 30, endpoint 235264781 + 387420489 z. -/
def route1599 : Chain :=
  ⟨⟨5868359506, 9663676416⟩, 30, [], 30⟩

theorem line1599 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5868359506 9663676416 :=
  path (face J) hinv route1599 (by decide +kernel)

/-- n = 5094100 (mod 8388608): B = 5868403282 (mod 9663676416), clock 30, endpoint 235266536 + 387420489 z. -/
def route1600 : Chain :=
  ⟨⟨5868403282, 9663676416⟩, 30, [], 30⟩

theorem line1600 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5868403282 9663676416 :=
  path (face J) hinv route1600 (by decide +kernel)

/-- n = 5094206 (mod 8388608): B = 5868525394 (mod 9663676416), clock 30, endpoint 235271432 + 387420489 z. -/
def route1601 : Chain :=
  ⟨⟨5868525394, 9663676416⟩, 30, [], 30⟩

theorem line1601 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5868525394 9663676416 :=
  path (face J) hinv route1601 (by decide +kernel)

/-- n = 5094307 (mod 8388608): B = 5868641746 (mod 9663676416), clock 30, endpoint 26141789 + 43046721 z. -/
def route1602 : Chain :=
  ⟨⟨5868641746, 9663676416⟩, 30, [], 30⟩

theorem line1602 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5868641746 9663676416 :=
  path (face J) hinv route1602 (by decide +kernel)

/-- n = 5094708 (mod 8388608): B = 5869103698 (mod 9663676416), clock 30, endpoint 235294616 + 387420489 z. -/
def route1603 : Chain :=
  ⟨⟨5869103698, 9663676416⟩, 30, [], 30⟩

theorem line1603 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5869103698 9663676416 :=
  path (face J) hinv route1603 (by decide +kernel)

/-- n = 5095019 (mod 8388608): B = 5869461970 (mod 9663676416), clock 30, endpoint 26145443 + 43046721 z. -/
def route1604 : Chain :=
  ⟨⟨5869461970, 9663676416⟩, 30, [], 30⟩

theorem line1604 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5869461970 9663676416 :=
  path (face J) hinv route1604 (by decide +kernel)

/-- n = 5095300 (mod 8388608): B = 5869785682 (mod 9663676416), clock 30, endpoint 705965870 + 1162261467 z. -/
def route1605 : Chain :=
  ⟨⟨5869785682, 9663676416⟩, 30, [], 30⟩

theorem line1605 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5869785682 9663676416 :=
  path (face J) hinv route1605 (by decide +kernel)

/-- n = 5095575 (mod 8388608): B = 5870102482 (mod 9663676416), clock 30, endpoint 2118011915 + 3486784401 z. -/
def route1606 : Chain :=
  ⟨⟨5870102482, 9663676416⟩, 30, [], 30⟩

theorem line1606 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5870102482 9663676416 :=
  path (face J) hinv route1606 (by decide +kernel)

/-- n = 5095578 (mod 8388608): B = 5870105938 (mod 9663676416), clock 30, endpoint 706004387 + 1162261467 z. -/
def route1607 : Chain :=
  ⟨⟨5870105938, 9663676416⟩, 30, [], 30⟩

theorem line1607 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5870105938 9663676416 :=
  path (face J) hinv route1607 (by decide +kernel)

/-- n = 5095582 (mod 8388608): B = 5870110546 (mod 9663676416), clock 30, endpoint 235334981 + 387420489 z. -/
def route1608 : Chain :=
  ⟨⟨5870110546, 9663676416⟩, 30, [], 30⟩

theorem line1608 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5870110546 9663676416 :=
  path (face J) hinv route1608 (by decide +kernel)

/-- n = 5095871 (mod 8388608): B = 5870443474 (mod 9663676416), clock 30, endpoint 235348328 + 387420489 z. -/
def route1609 : Chain :=
  ⟨⟨5870443474, 9663676416⟩, 30, [], 30⟩

theorem line1609 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5870443474 9663676416 :=
  path (face J) hinv route1609 (by decide +kernel)

/-- n = 5096063 (mod 8388608): B = 5870664658 (mod 9663676416), clock 30, endpoint 78452399 + 129140163 z. -/
def route1610 : Chain :=
  ⟨⟨5870664658, 9663676416⟩, 30, [], 30⟩

theorem line1610 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5870664658 9663676416 :=
  path (face J) hinv route1610 (by decide +kernel)

/-- n = 5096170 (mod 8388608): B = 5870787922 (mod 9663676416), clock 30, endpoint 78454046 + 129140163 z. -/
def route1611 : Chain :=
  ⟨⟨5870787922, 9663676416⟩, 30, [], 30⟩

theorem line1611 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5870787922 9663676416 :=
  path (face J) hinv route1611 (by decide +kernel)

/-- n = 5096255 (mod 8388608): B = 5870885842 (mod 9663676416), clock 30, endpoint 706098188 + 1162261467 z. -/
def route1612 : Chain :=
  ⟨⟨5870885842, 9663676416⟩, 30, [], 30⟩

theorem line1612 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5870885842 9663676416 :=
  path (face J) hinv route1612 (by decide +kernel)

/-- n = 5096436 (mod 8388608): B = 5871094354 (mod 9663676416), clock 30, endpoint 78458141 + 129140163 z. -/
def route1613 : Chain :=
  ⟨⟨5871094354, 9663676416⟩, 30, [], 30⟩

theorem line1613 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5871094354 9663676416 :=
  path (face J) hinv route1613 (by decide +kernel)

/-- n = 5096695 (mod 8388608): B = 5871392722 (mod 9663676416), clock 30, endpoint 706159154 + 1162261467 z. -/
def route1614 : Chain :=
  ⟨⟨5871392722, 9663676416⟩, 30, [], 30⟩

theorem line1614 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5871392722 9663676416 :=
  path (face J) hinv route1614 (by decide +kernel)

/-- n = 5096968 (mod 8388608): B = 5871707218 (mod 9663676416), clock 30, endpoint 78466331 + 129140163 z. -/
def route1615 : Chain :=
  ⟨⟨5871707218, 9663676416⟩, 30, [], 30⟩

theorem line1615 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5871707218 9663676416 :=
  path (face J) hinv route1615 (by decide +kernel)

/-- n = 5097286 (mod 8388608): B = 5872073554 (mod 9663676416), clock 30, endpoint 78471227 + 129140163 z. -/
def route1616 : Chain :=
  ⟨⟨5872073554, 9663676416⟩, 30, [], 30⟩

theorem line1616 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5872073554 9663676416 :=
  path (face J) hinv route1616 (by decide +kernel)

/-- n = 5097522 (mod 8388608): B = 5872345426 (mod 9663676416), clock 30, endpoint 706273733 + 1162261467 z. -/
def route1617 : Chain :=
  ⟨⟨5872345426, 9663676416⟩, 30, [], 30⟩

theorem line1617 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5872345426 9663676416 :=
  path (face J) hinv route1617 (by decide +kernel)

/-- n = 5097560 (mod 8388608): B = 5872389202 (mod 9663676416), clock 30, endpoint 706278998 + 1162261467 z. -/
def route1618 : Chain :=
  ⟨⟨5872389202, 9663676416⟩, 30, [], 30⟩

theorem line1618 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5872389202 9663676416 :=
  path (face J) hinv route1618 (by decide +kernel)

/-- n = 5097613 (mod 8388608): B = 5872450258 (mod 9663676416), clock 30, endpoint 26158754 + 43046721 z. -/
def route1619 : Chain :=
  ⟨⟨5872450258, 9663676416⟩, 30, [], 30⟩

theorem line1619 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5872450258 9663676416 :=
  path (face J) hinv route1619 (by decide +kernel)

/-- n = 5097798 (mod 8388608): B = 5872663378 (mod 9663676416), clock 30, endpoint 706311974 + 1162261467 z. -/
def route1620 : Chain :=
  ⟨⟨5872663378, 9663676416⟩, 30, [], 30⟩

theorem line1620 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5872663378 9663676416 :=
  path (face J) hinv route1620 (by decide +kernel)

/-- n = 5098074 (mod 8388608): B = 5872981330 (mod 9663676416), clock 30, endpoint 2119050641 + 3486784401 z. -/
def route1621 : Chain :=
  ⟨⟨5872981330, 9663676416⟩, 30, [], 30⟩

theorem line1621 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5872981330 9663676416 :=
  path (face J) hinv route1621 (by decide +kernel)

/-- n = 5098174 (mod 8388608): B = 5873096530 (mod 9663676416), clock 30, endpoint 235454690 + 387420489 z. -/
def route1622 : Chain :=
  ⟨⟨5873096530, 9663676416⟩, 30, [], 30⟩

theorem line1622 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5873096530 9663676416 :=
  path (face J) hinv route1622 (by decide +kernel)

/-- n = 5098334 (mod 8388608): B = 5873280850 (mod 9663676416), clock 30, endpoint 19072428419 + 31381059609 z. -/
def route1623 : Chain :=
  ⟨⟨5873280850, 9663676416⟩, 30, [], 30⟩

theorem line1623 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5873280850 9663676416 :=
  path (face J) hinv route1623 (by decide +kernel)

/-- n = 5098345 (mod 8388608): B = 5873293522 (mod 9663676416), clock 30, endpoint 2119163285 + 3486784401 z. -/
def route1624 : Chain :=
  ⟨⟨5873293522, 9663676416⟩, 30, [], 30⟩

theorem line1624 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5873293522 9663676416 :=
  path (face J) hinv route1624 (by decide +kernel)

/-- n = 5098548 (mod 8388608): B = 5873527378 (mod 9663676416), clock 30, endpoint 706415888 + 1162261467 z. -/
def route1625 : Chain :=
  ⟨⟨5873527378, 9663676416⟩, 30, [], 30⟩

theorem line1625 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5873527378 9663676416 :=
  path (face J) hinv route1625 (by decide +kernel)

/-- n = 5098842 (mod 8388608): B = 5873866066 (mod 9663676416), clock 30, endpoint 706456622 + 1162261467 z. -/
def route1626 : Chain :=
  ⟨⟨5873866066, 9663676416⟩, 30, [], 30⟩

theorem line1626 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5873866066 9663676416 :=
  path (face J) hinv route1626 (by decide +kernel)

/-- n = 5099157 (mod 8388608): B = 5874228946 (mod 9663676416), clock 30, endpoint 8722226 + 14348907 z. -/
def route1627 : Chain :=
  ⟨⟨5874228946, 9663676416⟩, 30, [], 30⟩

theorem line1627 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5874228946 9663676416 :=
  path (face J) hinv route1627 (by decide +kernel)

/-- n = 5099381 (mod 8388608): B = 5874486994 (mod 9663676416), clock 30, endpoint 235510436 + 387420489 z. -/
def route1628 : Chain :=
  ⟨⟨5874486994, 9663676416⟩, 30, [], 30⟩

theorem line1628 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5874486994 9663676416 :=
  path (face J) hinv route1628 (by decide +kernel)

/-- n = 5099768 (mod 8388608): B = 5874932818 (mod 9663676416), clock 30, endpoint 2119754765 + 3486784401 z. -/
def route1629 : Chain :=
  ⟨⟨5874932818, 9663676416⟩, 30, [], 30⟩

theorem line1629 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5874932818 9663676416 :=
  path (face J) hinv route1629 (by decide +kernel)

/-- n = 5099964 (mod 8388608): B = 5875158610 (mod 9663676416), clock 30, endpoint 706612079 + 1162261467 z. -/
def route1630 : Chain :=
  ⟨⟨5875158610, 9663676416⟩, 30, [], 30⟩

theorem line1630 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5875158610 9663676416 :=
  path (face J) hinv route1630 (by decide +kernel)

/-- n = 5100158 (mod 8388608): B = 5875382098 (mod 9663676416), clock 30, endpoint 2119916873 + 3486784401 z. -/
def route1631 : Chain :=
  ⟨⟨5875382098, 9663676416⟩, 30, [], 30⟩

theorem line1631 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5875382098 9663676416 :=
  path (face J) hinv route1631 (by decide +kernel)

/-- n = 5100314 (mod 8388608): B = 5875561810 (mod 9663676416), clock 30, endpoint 706660571 + 1162261467 z. -/
def route1632 : Chain :=
  ⟨⟨5875561810, 9663676416⟩, 30, [], 30⟩

theorem line1632 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5875561810 9663676416 :=
  path (face J) hinv route1632 (by decide +kernel)

/-- n = 5100340 (mod 8388608): B = 5875591762 (mod 9663676416), clock 30, endpoint 235554725 + 387420489 z. -/
def route1633 : Chain :=
  ⟨⟨5875591762, 9663676416⟩, 30, [], 30⟩

theorem line1633 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5875591762 9663676416 :=
  path (face J) hinv route1633 (by decide +kernel)

/-- n = 5100500 (mod 8388608): B = 5875776082 (mod 9663676416), clock 30, endpoint 2120059028 + 3486784401 z. -/
def route1634 : Chain :=
  ⟨⟨5875776082, 9663676416⟩, 30, [], 30⟩

theorem line1634 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5875776082 9663676416 :=
  path (face J) hinv route1634 (by decide +kernel)

/-- n = 5100742 (mod 8388608): B = 5876054866 (mod 9663676416), clock 30, endpoint 235573292 + 387420489 z. -/
def route1635 : Chain :=
  ⟨⟨5876054866, 9663676416⟩, 30, [], 30⟩

theorem line1635 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5876054866 9663676416 :=
  path (face J) hinv route1635 (by decide +kernel)

/-- n = 5101313 (mod 8388608): B = 5876712658 (mod 9663676416), clock 30, endpoint 235599662 + 387420489 z. -/
def route1636 : Chain :=
  ⟨⟨5876712658, 9663676416⟩, 30, [], 30⟩

theorem line1636 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5876712658 9663676416 :=
  path (face J) hinv route1636 (by decide +kernel)

/-- n = 5101817 (mod 8388608): B = 5877293266 (mod 9663676416), clock 30, endpoint 26180327 + 43046721 z. -/
def route1637 : Chain :=
  ⟨⟨5877293266, 9663676416⟩, 30, [], 30⟩

theorem line1637 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5877293266 9663676416 :=
  path (face J) hinv route1637 (by decide +kernel)

/-- n = 5102115 (mod 8388608): B = 5877636562 (mod 9663676416), clock 30, endpoint 706910105 + 1162261467 z. -/
def route1638 : Chain :=
  ⟨⟨5877636562, 9663676416⟩, 30, [], 30⟩

theorem line1638 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5877636562 9663676416 :=
  path (face J) hinv route1638 (by decide +kernel)

/-- n = 5102127 (mod 8388608): B = 5877650386 (mod 9663676416), clock 30, endpoint 706911767 + 1162261467 z. -/
def route1639 : Chain :=
  ⟨⟨5877650386, 9663676416⟩, 30, [], 30⟩

theorem line1639 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5877650386 9663676416 :=
  path (face J) hinv route1639 (by decide +kernel)

/-- n = 5102637 (mod 8388608): B = 5878237906 (mod 9663676416), clock 30, endpoint 78553604 + 129140163 z. -/
def route1640 : Chain :=
  ⟨⟨5878237906, 9663676416⟩, 30, [], 30⟩

theorem line1640 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5878237906 9663676416 :=
  path (face J) hinv route1640 (by decide +kernel)

/-- n = 5102650 (mod 8388608): B = 5878252882 (mod 9663676416), clock 30, endpoint 6362858063 + 10460353203 z. -/
def route1641 : Chain :=
  ⟨⟨5878252882, 9663676416⟩, 30, [], 30⟩

theorem line1641 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5878252882 9663676416 :=
  path (face J) hinv route1641 (by decide +kernel)

/-- n = 5102730 (mod 8388608): B = 5878345042 (mod 9663676416), clock 30, endpoint 706995317 + 1162261467 z. -/
def route1642 : Chain :=
  ⟨⟨5878345042, 9663676416⟩, 30, [], 30⟩

theorem line1642 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5878345042 9663676416 :=
  path (face J) hinv route1642 (by decide +kernel)

/-- n = 5102871 (mod 8388608): B = 5878507474 (mod 9663676416), clock 30, endpoint 235671617 + 387420489 z. -/
def route1643 : Chain :=
  ⟨⟨5878507474, 9663676416⟩, 30, [], 30⟩

theorem line1643 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5878507474 9663676416 :=
  path (face J) hinv route1643 (by decide +kernel)

/-- n = 5102936 (mod 8388608): B = 5878582354 (mod 9663676416), clock 30, endpoint 707023856 + 1162261467 z. -/
def route1644 : Chain :=
  ⟨⟨5878582354, 9663676416⟩, 30, [], 30⟩

theorem line1644 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5878582354 9663676416 :=
  path (face J) hinv route1644 (by decide +kernel)

/-- n = 5103050 (mod 8388608): B = 5878713682 (mod 9663676416), clock 30, endpoint 707039651 + 1162261467 z. -/
def route1645 : Chain :=
  ⟨⟨5878713682, 9663676416⟩, 30, [], 30⟩

theorem line1645 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5878713682 9663676416 :=
  path (face J) hinv route1645 (by decide +kernel)

/-- n = 5103051 (mod 8388608): B = 5878714834 (mod 9663676416), clock 30, endpoint 235679930 + 387420489 z. -/
def route1646 : Chain :=
  ⟨⟨5878714834, 9663676416⟩, 30, [], 30⟩

theorem line1646 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5878714834 9663676416 :=
  path (face J) hinv route1646 (by decide +kernel)

/-- n = 5103274 (mod 8388608): B = 5878971730 (mod 9663676416), clock 30, endpoint 235690229 + 387420489 z. -/
def route1647 : Chain :=
  ⟨⟨5878971730, 9663676416⟩, 30, [], 30⟩

theorem line1647 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5878971730 9663676416 :=
  path (face J) hinv route1647 (by decide +kernel)

/-- n = 5103445 (mod 8388608): B = 5879168722 (mod 9663676416), clock 30, endpoint 707094380 + 1162261467 z. -/
def route1648 : Chain :=
  ⟨⟨5879168722, 9663676416⟩, 30, [], 30⟩

theorem line1648 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5879168722 9663676416 :=
  path (face J) hinv route1648 (by decide +kernel)

/-- n = 5103555 (mod 8388608): B = 5879295442 (mod 9663676416), clock 30, endpoint 235703207 + 387420489 z. -/
def route1649 : Chain :=
  ⟨⟨5879295442, 9663676416⟩, 30, [], 30⟩

theorem line1649 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5879295442 9663676416 :=
  path (face J) hinv route1649 (by decide +kernel)

/-- n = 5103730 (mod 8388608): B = 5879497042 (mod 9663676416), clock 30, endpoint 235711289 + 387420489 z. -/
def route1650 : Chain :=
  ⟨⟨5879497042, 9663676416⟩, 30, [], 30⟩

theorem line1650 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5879497042 9663676416 :=
  path (face J) hinv route1650 (by decide +kernel)

/-- n = 5103762 (mod 8388608): B = 5879533906 (mod 9663676416), clock 30, endpoint 707138300 + 1162261467 z. -/
def route1651 : Chain :=
  ⟨⟨5879533906, 9663676416⟩, 30, [], 30⟩

theorem line1651 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5879533906 9663676416 :=
  path (face J) hinv route1651 (by decide +kernel)

/-- n = 5103768 (mod 8388608): B = 5879540818 (mod 9663676416), clock 30, endpoint 235713044 + 387420489 z. -/
def route1652 : Chain :=
  ⟨⟨5879540818, 9663676416⟩, 30, [], 30⟩

theorem line1652 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5879540818 9663676416 :=
  path (face J) hinv route1652 (by decide +kernel)

/-- n = 5104211 (mod 8388608): B = 5880051154 (mod 9663676416), clock 30, endpoint 26192612 + 43046721 z. -/
def route1653 : Chain :=
  ⟨⟨5880051154, 9663676416⟩, 30, [], 30⟩

theorem line1653 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5880051154 9663676416 :=
  path (face J) hinv route1653 (by decide +kernel)

/-- n = 5104322 (mod 8388608): B = 5880179026 (mod 9663676416), clock 30, endpoint 707215889 + 1162261467 z. -/
def route1654 : Chain :=
  ⟨⟨5880179026, 9663676416⟩, 30, [], 30⟩

theorem line1654 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5880179026 9663676416 :=
  path (face J) hinv route1654 (by decide +kernel)

/-- n = 5104333 (mod 8388608): B = 5880191698 (mod 9663676416), clock 30, endpoint 78579713 + 129140163 z. -/
def route1655 : Chain :=
  ⟨⟨5880191698, 9663676416⟩, 30, [], 30⟩

theorem line1655 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5880191698 9663676416 :=
  path (face J) hinv route1655 (by decide +kernel)

/-- n = 5104511 (mod 8388608): B = 5880396754 (mod 9663676416), clock 30, endpoint 235747361 + 387420489 z. -/
def route1656 : Chain :=
  ⟨⟨5880396754, 9663676416⟩, 30, [], 30⟩

theorem line1656 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5880396754 9663676416 :=
  path (face J) hinv route1656 (by decide +kernel)

/-- n = 5104794 (mod 8388608): B = 5880722770 (mod 9663676416), clock 30, endpoint 235760429 + 387420489 z. -/
def route1657 : Chain :=
  ⟨⟨5880722770, 9663676416⟩, 30, [], 30⟩

theorem line1657 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5880722770 9663676416 :=
  path (face J) hinv route1657 (by decide +kernel)

/-- n = 5105201 (mod 8388608): B = 5881191634 (mod 9663676416), clock 30, endpoint 707337677 + 1162261467 z. -/
def route1658 : Chain :=
  ⟨⟨5881191634, 9663676416⟩, 30, [], 30⟩

theorem line1658 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5881191634 9663676416 :=
  path (face J) hinv route1658 (by decide +kernel)

/-- n = 5105262 (mod 8388608): B = 5881261906 (mod 9663676416), clock 30, endpoint 6366115154 + 10460353203 z. -/
def route1659 : Chain :=
  ⟨⟨5881261906, 9663676416⟩, 30, [], 30⟩

theorem line1659 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5881261906 9663676416 :=
  path (face J) hinv route1659 (by decide +kernel)

/-- n = 5105379 (mod 8388608): B = 5881396690 (mod 9663676416), clock 30, endpoint 26198606 + 43046721 z. -/
def route1660 : Chain :=
  ⟨⟨5881396690, 9663676416⟩, 30, [], 30⟩

theorem line1660 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5881396690 9663676416 :=
  path (face J) hinv route1660 (by decide +kernel)

/-- n = 5105455 (mod 8388608): B = 5881484242 (mod 9663676416), clock 30, endpoint 235790957 + 387420489 z. -/
def route1661 : Chain :=
  ⟨⟨5881484242, 9663676416⟩, 30, [], 30⟩

theorem line1661 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5881484242 9663676416 :=
  path (face J) hinv route1661 (by decide +kernel)

/-- n = 5105473 (mod 8388608): B = 5881504978 (mod 9663676416), clock 30, endpoint 78597263 + 129140163 z. -/
def route1662 : Chain :=
  ⟨⟨5881504978, 9663676416⟩, 30, [], 30⟩

theorem line1662 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5881504978 9663676416 :=
  path (face J) hinv route1662 (by decide +kernel)

/-- n = 5105625 (mod 8388608): B = 5881680082 (mod 9663676416), clock 30, endpoint 78599603 + 129140163 z. -/
def route1663 : Chain :=
  ⟨⟨5881680082, 9663676416⟩, 30, [], 30⟩

theorem line1663 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5881680082 9663676416 :=
  path (face J) hinv route1663 (by decide +kernel)

/-- n = 5106543 (mod 8388608): B = 5882737618 (mod 9663676416), clock 30, endpoint 707523614 + 1162261467 z. -/
def route1664 : Chain :=
  ⟨⟨5882737618, 9663676416⟩, 30, [], 30⟩

theorem line1664 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5882737618 9663676416 :=
  path (face J) hinv route1664 (by decide +kernel)

/-- n = 5106645 (mod 8388608): B = 5882855122 (mod 9663676416), clock 30, endpoint 707537747 + 1162261467 z. -/
def route1665 : Chain :=
  ⟨⟨5882855122, 9663676416⟩, 30, [], 30⟩

theorem line1665 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5882855122 9663676416 :=
  path (face J) hinv route1665 (by decide +kernel)

/-- n = 5107335 (mod 8388608): B = 5883650002 (mod 9663676416), clock 30, endpoint 78625928 + 129140163 z. -/
def route1666 : Chain :=
  ⟨⟨5883650002, 9663676416⟩, 30, [], 30⟩

theorem line1666 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5883650002 9663676416 :=
  path (face J) hinv route1666 (by decide +kernel)

/-- n = 5107751 (mod 8388608): B = 5884129234 (mod 9663676416), clock 30, endpoint 2123072957 + 3486784401 z. -/
def route1667 : Chain :=
  ⟨⟨5884129234, 9663676416⟩, 30, [], 30⟩

theorem line1667 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5884129234 9663676416 :=
  path (face J) hinv route1667 (by decide +kernel)

/-- n = 5107791 (mod 8388608): B = 5884175314 (mod 9663676416), clock 30, endpoint 78632948 + 129140163 z. -/
def route1668 : Chain :=
  ⟨⟨5884175314, 9663676416⟩, 30, [], 30⟩

theorem line1668 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5884175314 9663676416 :=
  path (face J) hinv route1668 (by decide +kernel)

/-- n = 5108024 (mod 8388608): B = 5884443730 (mod 9663676416), clock 30, endpoint 235909604 + 387420489 z. -/
def route1669 : Chain :=
  ⟨⟨5884443730, 9663676416⟩, 30, [], 30⟩

theorem line1669 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5884443730 9663676416 :=
  path (face J) hinv route1669 (by decide +kernel)

/-- n = 5108078 (mod 8388608): B = 5884505938 (mod 9663676416), clock 30, endpoint 2123208875 + 3486784401 z. -/
def route1670 : Chain :=
  ⟨⟨5884505938, 9663676416⟩, 30, [], 30⟩

theorem line1670 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5884505938 9663676416 :=
  path (face J) hinv route1670 (by decide +kernel)

/-- n = 5108100 (mod 8388608): B = 5884531282 (mod 9663676416), clock 30, endpoint 235913114 + 387420489 z. -/
def route1671 : Chain :=
  ⟨⟨5884531282, 9663676416⟩, 30, [], 30⟩

theorem line1671 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5884531282 9663676416 :=
  path (face J) hinv route1671 (by decide +kernel)

/-- n = 5108315 (mod 8388608): B = 5884778962 (mod 9663676416), clock 30, endpoint 26213672 + 43046721 z. -/
def route1672 : Chain :=
  ⟨⟨5884778962, 9663676416⟩, 30, [], 30⟩

theorem line1672 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5884778962 9663676416 :=
  path (face J) hinv route1672 (by decide +kernel)

/-- n = 5108682 (mod 8388608): B = 5885201746 (mod 9663676416), clock 30, endpoint 707819978 + 1162261467 z. -/
def route1673 : Chain :=
  ⟨⟨5885201746, 9663676416⟩, 30, [], 30⟩

theorem line1673 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5885201746 9663676416 :=
  path (face J) hinv route1673 (by decide +kernel)

/-- n = 5109096 (mod 8388608): B = 5885678674 (mod 9663676416), clock 30, endpoint 235959113 + 387420489 z. -/
def route1674 : Chain :=
  ⟨⟨5885678674, 9663676416⟩, 30, [], 30⟩

theorem line1674 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5885678674 9663676416 :=
  path (face J) hinv route1674 (by decide +kernel)

/-- n = 5109126 (mod 8388608): B = 5885713234 (mod 9663676416), clock 30, endpoint 235960499 + 387420489 z. -/
def route1675 : Chain :=
  ⟨⟨5885713234, 9663676416⟩, 30, [], 30⟩

theorem line1675 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5885713234 9663676416 :=
  path (face J) hinv route1675 (by decide +kernel)

/-- n = 5109550 (mod 8388608): B = 5886201682 (mod 9663676416), clock 30, endpoint 2123820722 + 3486784401 z. -/
def route1676 : Chain :=
  ⟨⟨5886201682, 9663676416⟩, 30, [], 30⟩

theorem line1676 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5886201682 9663676416 :=
  path (face J) hinv route1676 (by decide +kernel)

/-- n = 5109636 (mod 8388608): B = 5886300754 (mod 9663676416), clock 30, endpoint 2123856470 + 3486784401 z. -/
def route1677 : Chain :=
  ⟨⟨5886300754, 9663676416⟩, 30, [], 30⟩

theorem line1677 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5886300754 9663676416 :=
  path (face J) hinv route1677 (by decide +kernel)

/-- n = 5109688 (mod 8388608): B = 5886360658 (mod 9663676416), clock 30, endpoint 707959361 + 1162261467 z. -/
def route1678 : Chain :=
  ⟨⟨5886360658, 9663676416⟩, 30, [], 30⟩

theorem line1678 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5886360658 9663676416 :=
  path (face J) hinv route1678 (by decide +kernel)

/-- n = 5109898 (mod 8388608): B = 5886602578 (mod 9663676416), clock 30, endpoint 707988458 + 1162261467 z. -/
def route1679 : Chain :=
  ⟨⟨5886602578, 9663676416⟩, 30, [], 30⟩

theorem line1679 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5886602578 9663676416 :=
  path (face J) hinv route1679 (by decide +kernel)

/-- n = 5110058 (mod 8388608): B = 5886786898 (mod 9663676416), clock 30, endpoint 6372095627 + 10460353203 z. -/
def route1680 : Chain :=
  ⟨⟨5886786898, 9663676416⟩, 30, [], 30⟩

theorem line1680 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5886786898 9663676416 :=
  path (face J) hinv route1680 (by decide +kernel)

/-- n = 5110120 (mod 8388608): B = 5886858322 (mod 9663676416), clock 30, endpoint 2124057647 + 3486784401 z. -/
def route1681 : Chain :=
  ⟨⟨5886858322, 9663676416⟩, 30, [], 30⟩

theorem line1681 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5886858322 9663676416 :=
  path (face J) hinv route1681 (by decide +kernel)

/-- n = 5110274 (mod 8388608): B = 5887035730 (mod 9663676416), clock 30, endpoint 236013518 + 387420489 z. -/
def route1682 : Chain :=
  ⟨⟨5887035730, 9663676416⟩, 30, [], 30⟩

theorem line1682 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5887035730 9663676416 :=
  path (face J) hinv route1682 (by decide +kernel)

/-- n = 5111110 (mod 8388608): B = 5887998802 (mod 9663676416), clock 30, endpoint 236052128 + 387420489 z. -/
def route1683 : Chain :=
  ⟨⟨5887998802, 9663676416⟩, 30, [], 30⟩

theorem line1683 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5887998802 9663676416 :=
  path (face J) hinv route1683 (by decide +kernel)

/-- n = 5111251 (mod 8388608): B = 5888161234 (mod 9663676416), clock 30, endpoint 708175919 + 1162261467 z. -/
def route1684 : Chain :=
  ⟨⟨5888161234, 9663676416⟩, 30, [], 30⟩

theorem line1684 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5888161234 9663676416 :=
  path (face J) hinv route1684 (by decide +kernel)

/-- n = 5111255 (mod 8388608): B = 5888165842 (mod 9663676416), clock 30, endpoint 2124529418 + 3486784401 z. -/
def route1685 : Chain :=
  ⟨⟨5888165842, 9663676416⟩, 30, [], 30⟩

theorem line1685 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5888165842 9663676416 :=
  path (face J) hinv route1685 (by decide +kernel)

/-- n = 5111551 (mod 8388608): B = 5888506834 (mod 9663676416), clock 30, endpoint 2124652457 + 3486784401 z. -/
def route1686 : Chain :=
  ⟨⟨5888506834, 9663676416⟩, 30, [], 30⟩

theorem line1686 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5888506834 9663676416 :=
  path (face J) hinv route1686 (by decide +kernel)

/-- n = 5111614 (mod 8388608): B = 5888579410 (mod 9663676416), clock 30, endpoint 26230601 + 43046721 z. -/
def route1687 : Chain :=
  ⟨⟨5888579410, 9663676416⟩, 30, [], 30⟩

theorem line1687 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5888579410 9663676416 :=
  path (face J) hinv route1687 (by decide +kernel)

/-- n = 5111638 (mod 8388608): B = 5888607058 (mod 9663676416), clock 30, endpoint 708229538 + 1162261467 z. -/
def route1688 : Chain :=
  ⟨⟨5888607058, 9663676416⟩, 30, [], 30⟩

theorem line1688 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5888607058 9663676416 :=
  path (face J) hinv route1688 (by decide +kernel)

/-- n = 5111646 (mod 8388608): B = 5888616274 (mod 9663676416), clock 30, endpoint 708230648 + 1162261467 z. -/
def route1689 : Chain :=
  ⟨⟨5888616274, 9663676416⟩, 30, [], 30⟩

theorem line1689 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5888616274 9663676416 :=
  path (face J) hinv route1689 (by decide +kernel)

/-- n = 5112192 (mod 8388608): B = 5889245266 (mod 9663676416), clock 30, endpoint 78700700 + 129140163 z. -/
def route1690 : Chain :=
  ⟨⟨5889245266, 9663676416⟩, 30, [], 30⟩

theorem line1690 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5889245266 9663676416 :=
  path (face J) hinv route1690 (by decide +kernel)

/-- n = 5112196 (mod 8388608): B = 5889249874 (mod 9663676416), clock 30, endpoint 708306851 + 1162261467 z. -/
def route1691 : Chain :=
  ⟨⟨5889249874, 9663676416⟩, 30, [], 30⟩

theorem line1691 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5889249874 9663676416 :=
  path (face J) hinv route1691 (by decide +kernel)

/-- n = 5112227 (mod 8388608): B = 5889285586 (mod 9663676416), clock 30, endpoint 78701240 + 129140163 z. -/
def route1692 : Chain :=
  ⟨⟨5889285586, 9663676416⟩, 30, [], 30⟩

theorem line1692 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5889285586 9663676416 :=
  path (face J) hinv route1692 (by decide +kernel)

/-- n = 5112237 (mod 8388608): B = 5889297106 (mod 9663676416), clock 30, endpoint 78701393 + 129140163 z. -/
def route1693 : Chain :=
  ⟨⟨5889297106, 9663676416⟩, 30, [], 30⟩

theorem line1693 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5889297106 9663676416 :=
  path (face J) hinv route1693 (by decide +kernel)

/-- n = 5112440 (mod 8388608): B = 5889530962 (mod 9663676416), clock 30, endpoint 236113553 + 387420489 z. -/
def route1694 : Chain :=
  ⟨⟨5889530962, 9663676416⟩, 30, [], 30⟩

theorem line1694 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5889530962 9663676416 :=
  path (face J) hinv route1694 (by decide +kernel)

/-- n = 5113142 (mod 8388608): B = 5890339666 (mod 9663676416), clock 30, endpoint 78715325 + 129140163 z. -/
def route1695 : Chain :=
  ⟨⟨5890339666, 9663676416⟩, 30, [], 30⟩

theorem line1695 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5890339666 9663676416 :=
  path (face J) hinv route1695 (by decide +kernel)

/-- n = 5113224 (mod 8388608): B = 5890434130 (mod 9663676416), clock 30, endpoint 708449282 + 1162261467 z. -/
def route1696 : Chain :=
  ⟨⟨5890434130, 9663676416⟩, 30, [], 30⟩

theorem line1696 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5890434130 9663676416 :=
  path (face J) hinv route1696 (by decide +kernel)

/-- n = 5113446 (mod 8388608): B = 5890689874 (mod 9663676416), clock 30, endpoint 78720005 + 129140163 z. -/
def route1697 : Chain :=
  ⟨⟨5890689874, 9663676416⟩, 30, [], 30⟩

theorem line1697 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5890689874 9663676416 :=
  path (face J) hinv route1697 (by decide +kernel)

/-- n = 5113848 (mod 8388608): B = 5891152978 (mod 9663676416), clock 30, endpoint 708535739 + 1162261467 z. -/
def route1698 : Chain :=
  ⟨⟨5891152978, 9663676416⟩, 30, [], 30⟩

theorem line1698 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5891152978 9663676416 :=
  path (face J) hinv route1698 (by decide +kernel)

/-- n = 5115146 (mod 8388608): B = 5892648274 (mod 9663676416), clock 30, endpoint 236238527 + 387420489 z. -/
def route1699 : Chain :=
  ⟨⟨5892648274, 9663676416⟩, 30, [], 30⟩

theorem line1699 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5892648274 9663676416 :=
  path (face J) hinv route1699 (by decide +kernel)

/-- n = 5115555 (mod 8388608): B = 5893119442 (mod 9663676416), clock 30, endpoint 236257418 + 387420489 z. -/
def route1700 : Chain :=
  ⟨⟨5893119442, 9663676416⟩, 30, [], 30⟩

theorem line1700 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5893119442 9663676416 :=
  path (face J) hinv route1700 (by decide +kernel)

/-- n = 5115883 (mod 8388608): B = 5893497298 (mod 9663676416), clock 30, endpoint 236272565 + 387420489 z. -/
def route1701 : Chain :=
  ⟨⟨5893497298, 9663676416⟩, 30, [], 30⟩

theorem line1701 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5893497298 9663676416 :=
  path (face J) hinv route1701 (by decide +kernel)

/-- n = 5116225 (mod 8388608): B = 5893891282 (mod 9663676416), clock 30, endpoint 236288360 + 387420489 z. -/
def route1702 : Chain :=
  ⟨⟨5893891282, 9663676416⟩, 30, [], 30⟩

theorem line1702 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5893891282 9663676416 :=
  path (face J) hinv route1702 (by decide +kernel)

/-- n = 5116803 (mod 8388608): B = 5894557138 (mod 9663676416), clock 30, endpoint 236315054 + 387420489 z. -/
def route1703 : Chain :=
  ⟨⟨5894557138, 9663676416⟩, 30, [], 30⟩

theorem line1703 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5894557138 9663676416 :=
  path (face J) hinv route1703 (by decide +kernel)

/-- n = 5117742 (mod 8388608): B = 5895638866 (mod 9663676416), clock 30, endpoint 709075262 + 1162261467 z. -/
def route1704 : Chain :=
  ⟨⟨5895638866, 9663676416⟩, 30, [], 30⟩

theorem line1704 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5895638866 9663676416 :=
  path (face J) hinv route1704 (by decide +kernel)

/-- n = 5117970 (mod 8388608): B = 5895901522 (mod 9663676416), clock 30, endpoint 709106852 + 1162261467 z. -/
def route1705 : Chain :=
  ⟨⟨5895901522, 9663676416⟩, 30, [], 30⟩

theorem line1705 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5895901522 9663676416 :=
  path (face J) hinv route1705 (by decide +kernel)

/-- n = 5118057 (mod 8388608): B = 5896001746 (mod 9663676416), clock 30, endpoint 236372969 + 387420489 z. -/
def route1706 : Chain :=
  ⟨⟨5896001746, 9663676416⟩, 30, [], 30⟩

theorem line1706 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5896001746 9663676416 :=
  path (face J) hinv route1706 (by decide +kernel)

/-- n = 5118198 (mod 8388608): B = 5896164178 (mod 9663676416), clock 30, endpoint 709138442 + 1162261467 z. -/
def route1707 : Chain :=
  ⟨⟨5896164178, 9663676416⟩, 30, [], 30⟩

theorem line1707 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5896164178 9663676416 :=
  path (face J) hinv route1707 (by decide +kernel)

/-- n = 5118350 (mod 8388608): B = 5896339282 (mod 9663676416), clock 30, endpoint 709159502 + 1162261467 z. -/
def route1708 : Chain :=
  ⟨⟨5896339282, 9663676416⟩, 30, [], 30⟩

theorem line1708 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5896339282 9663676416 :=
  path (face J) hinv route1708 (by decide +kernel)

/-- n = 5119368 (mod 8388608): B = 5897512018 (mod 9663676416), clock 30, endpoint 2127901643 + 3486784401 z. -/
def route1709 : Chain :=
  ⟨⟨5897512018, 9663676416⟩, 30, [], 30⟩

theorem line1709 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5897512018 9663676416 :=
  path (face J) hinv route1709 (by decide +kernel)

/-- n = 5119608 (mod 8388608): B = 5897788498 (mod 9663676416), clock 30, endpoint 2128001402 + 3486784401 z. -/
def route1710 : Chain :=
  ⟨⟨5897788498, 9663676416⟩, 30, [], 30⟩

theorem line1710 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5897788498 9663676416 :=
  path (face J) hinv route1710 (by decide +kernel)

/-- n = 5119847 (mod 8388608): B = 5898063826 (mod 9663676416), clock 30, endpoint 709366916 + 1162261467 z. -/
def route1711 : Chain :=
  ⟨⟨5898063826, 9663676416⟩, 30, [], 30⟩

theorem line1711 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5898063826 9663676416 :=
  path (face J) hinv route1711 (by decide +kernel)

/-- n = 5119851 (mod 8388608): B = 5898068434 (mod 9663676416), clock 30, endpoint 78818609 + 129140163 z. -/
def route1712 : Chain :=
  ⟨⟨5898068434, 9663676416⟩, 30, [], 30⟩

theorem line1712 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5898068434 9663676416 :=
  path (face J) hinv route1712 (by decide +kernel)

/-- n = 5120179 (mod 8388608): B = 5898446290 (mod 9663676416), clock 30, endpoint 78823658 + 129140163 z. -/
def route1713 : Chain :=
  ⟨⟨5898446290, 9663676416⟩, 30, [], 30⟩

theorem line1713 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5898446290 9663676416 :=
  path (face J) hinv route1713 (by decide +kernel)

/-- n = 5120531 (mod 8388608): B = 5898851794 (mod 9663676416), clock 30, endpoint 709461686 + 1162261467 z. -/
def route1714 : Chain :=
  ⟨⟨5898851794, 9663676416⟩, 30, [], 30⟩

theorem line1714 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5898851794 9663676416 :=
  path (face J) hinv route1714 (by decide +kernel)

/-- n = 5120975 (mod 8388608): B = 5899363282 (mod 9663676416), clock 30, endpoint 236507735 + 387420489 z. -/
def route1715 : Chain :=
  ⟨⟨5899363282, 9663676416⟩, 30, [], 30⟩

theorem line1715 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5899363282 9663676416 :=
  path (face J) hinv route1715 (by decide +kernel)

/-- n = 5121462 (mod 8388608): B = 5899924306 (mod 9663676416), clock 30, endpoint 236530226 + 387420489 z. -/
def route1716 : Chain :=
  ⟨⟨5899924306, 9663676416⟩, 30, [], 30⟩

theorem line1716 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5899924306 9663676416 :=
  path (face J) hinv route1716 (by decide +kernel)

/-- n = 5121875 (mod 8388608): B = 5900400082 (mod 9663676416), clock 30, endpoint 78849767 + 129140163 z. -/
def route1717 : Chain :=
  ⟨⟨5900400082, 9663676416⟩, 30, [], 30⟩

theorem line1717 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5900400082 9663676416 :=
  path (face J) hinv route1717 (by decide +kernel)

/-- n = 5122033 (mod 8388608): B = 5900582098 (mod 9663676416), clock 30, endpoint 709669790 + 1162261467 z. -/
def route1718 : Chain :=
  ⟨⟨5900582098, 9663676416⟩, 30, [], 30⟩

theorem line1718 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5900582098 9663676416 :=
  path (face J) hinv route1718 (by decide +kernel)

/-- n = 5122788 (mod 8388608): B = 5901451858 (mod 9663676416), clock 30, endpoint 709774397 + 1162261467 z. -/
def route1719 : Chain :=
  ⟨⟨5901451858, 9663676416⟩, 30, [], 30⟩

theorem line1719 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5901451858 9663676416 :=
  path (face J) hinv route1719 (by decide +kernel)

/-- n = 5122825 (mod 8388608): B = 5901494482 (mod 9663676416), clock 30, endpoint 78864392 + 129140163 z. -/
def route1720 : Chain :=
  ⟨⟨5901494482, 9663676416⟩, 30, [], 30⟩

theorem line1720 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5901494482 9663676416 :=
  path (face J) hinv route1720 (by decide +kernel)

/-- n = 5123342 (mod 8388608): B = 5902090066 (mod 9663676416), clock 30, endpoint 26290784 + 43046721 z. -/
def route1721 : Chain :=
  ⟨⟨5902090066, 9663676416⟩, 30, [], 30⟩

theorem line1721 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5902090066 9663676416 :=
  path (face J) hinv route1721 (by decide +kernel)

/-- n = 5123813 (mod 8388608): B = 5902632658 (mod 9663676416), clock 30, endpoint 78879602 + 129140163 z. -/
def route1722 : Chain :=
  ⟨⟨5902632658, 9663676416⟩, 30, [], 30⟩

theorem line1722 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5902632658 9663676416 :=
  path (face J) hinv route1722 (by decide +kernel)

/-- n = 5123851 (mod 8388608): B = 5902676434 (mod 9663676416), clock 30, endpoint 78880187 + 129140163 z. -/
def route1723 : Chain :=
  ⟨⟨5902676434, 9663676416⟩, 30, [], 30⟩

theorem line1723 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5902676434 9663676416 :=
  path (face J) hinv route1723 (by decide +kernel)

/-- n = 5123863 (mod 8388608): B = 5902690258 (mod 9663676416), clock 30, endpoint 236641115 + 387420489 z. -/
def route1724 : Chain :=
  ⟨⟨5902690258, 9663676416⟩, 30, [], 30⟩

theorem line1724 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5902690258 9663676416 :=
  path (face J) hinv route1724 (by decide +kernel)

/-- n = 5123918 (mod 8388608): B = 5902753618 (mod 9663676416), clock 30, endpoint 709930961 + 1162261467 z. -/
def route1725 : Chain :=
  ⟨⟨5902753618, 9663676416⟩, 30, [], 30⟩

theorem line1725 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5902753618 9663676416 :=
  path (face J) hinv route1725 (by decide +kernel)

/-- n = 5124229 (mod 8388608): B = 5903111890 (mod 9663676416), clock 30, endpoint 2129922155 + 3486784401 z. -/
def route1726 : Chain :=
  ⟨⟨5903111890, 9663676416⟩, 30, [], 30⟩

theorem line1726 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5903111890 9663676416 :=
  path (face J) hinv route1726 (by decide +kernel)

/-- n = 5124856 (mod 8388608): B = 5903834194 (mod 9663676416), clock 30, endpoint 710060924 + 1162261467 z. -/
def route1727 : Chain :=
  ⟨⟨5903834194, 9663676416⟩, 30, [], 30⟩

theorem line1727 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5903834194 9663676416 :=
  path (face J) hinv route1727 (by decide +kernel)

/-- n = 5124928 (mod 8388608): B = 5903917138 (mod 9663676416), clock 30, endpoint 236690300 + 387420489 z. -/
def route1728 : Chain :=
  ⟨⟨5903917138, 9663676416⟩, 30, [], 30⟩

theorem line1728 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5903917138 9663676416 :=
  path (face J) hinv route1728 (by decide +kernel)

/-- n = 5124958 (mod 8388608): B = 5903951698 (mod 9663676416), clock 30, endpoint 236691686 + 387420489 z. -/
def route1729 : Chain :=
  ⟨⟨5903951698, 9663676416⟩, 30, [], 30⟩

theorem line1729 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5903951698 9663676416 :=
  path (face J) hinv route1729 (by decide +kernel)

/-- n = 5125186 (mod 8388608): B = 5904214354 (mod 9663676416), clock 30, endpoint 236702216 + 387420489 z. -/
def route1730 : Chain :=
  ⟨⟨5904214354, 9663676416⟩, 30, [], 30⟩

theorem line1730 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5904214354 9663676416 :=
  path (face J) hinv route1730 (by decide +kernel)

/-- n = 5125362 (mod 8388608): B = 5904417106 (mod 9663676416), clock 30, endpoint 710131031 + 1162261467 z. -/
def route1731 : Chain :=
  ⟨⟨5904417106, 9663676416⟩, 30, [], 30⟩

theorem line1731 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5904417106 9663676416 :=
  path (face J) hinv route1731 (by decide +kernel)

/-- n = 5125460 (mod 8388608): B = 5904530002 (mod 9663676416), clock 30, endpoint 236714870 + 387420489 z. -/
def route1732 : Chain :=
  ⟨⟨5904530002, 9663676416⟩, 30, [], 30⟩

theorem line1732 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5904530002 9663676416 :=
  path (face J) hinv route1732 (by decide +kernel)

/-- n = 5125482 (mod 8388608): B = 5904555346 (mod 9663676416), clock 30, endpoint 710147657 + 1162261467 z. -/
def route1733 : Chain :=
  ⟨⟨5904555346, 9663676416⟩, 30, [], 30⟩

theorem line1733 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5904555346 9663676416 :=
  path (face J) hinv route1733 (by decide +kernel)

/-- n = 5125952 (mod 8388608): B = 5905096786 (mod 9663676416), clock 30, endpoint 2130638330 + 3486784401 z. -/
def route1734 : Chain :=
  ⟨⟨5905096786, 9663676416⟩, 30, [], 30⟩

theorem line1734 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5905096786 9663676416 :=
  path (face J) hinv route1734 (by decide +kernel)

/-- n = 5125976 (mod 8388608): B = 5905124434 (mod 9663676416), clock 30, endpoint 710216102 + 1162261467 z. -/
def route1735 : Chain :=
  ⟨⟨5905124434, 9663676416⟩, 30, [], 30⟩

theorem line1735 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5905124434 9663676416 :=
  path (face J) hinv route1735 (by decide +kernel)

/-- n = 5126194 (mod 8388608): B = 5905375570 (mod 9663676416), clock 30, endpoint 6392216756 + 10460353203 z. -/
def route1736 : Chain :=
  ⟨⟨5905375570, 9663676416⟩, 30, [], 30⟩

theorem line1736 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5905375570 9663676416 :=
  path (face J) hinv route1736 (by decide +kernel)

/-- n = 5126262 (mod 8388608): B = 5905453906 (mod 9663676416), clock 30, endpoint 710255729 + 1162261467 z. -/
def route1737 : Chain :=
  ⟨⟨5905453906, 9663676416⟩, 30, [], 30⟩

theorem line1737 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5905453906 9663676416 :=
  path (face J) hinv route1737 (by decide +kernel)

/-- n = 5126341 (mod 8388608): B = 5905544914 (mod 9663676416), clock 30, endpoint 26306174 + 43046721 z. -/
def route1738 : Chain :=
  ⟨⟨5905544914, 9663676416⟩, 30, [], 30⟩

theorem line1738 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5905544914 9663676416 :=
  path (face J) hinv route1738 (by decide +kernel)

/-- n = 5126371 (mod 8388608): B = 5905579474 (mod 9663676416), clock 30, endpoint 236756945 + 387420489 z. -/
def route1739 : Chain :=
  ⟨⟨5905579474, 9663676416⟩, 30, [], 30⟩

theorem line1739 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5905579474 9663676416 :=
  path (face J) hinv route1739 (by decide +kernel)

/-- n = 5127463 (mod 8388608): B = 5906837458 (mod 9663676416), clock 30, endpoint 710422130 + 1162261467 z. -/
def route1740 : Chain :=
  ⟨⟨5906837458, 9663676416⟩, 30, [], 30⟩

theorem line1740 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5906837458 9663676416 :=
  path (face J) hinv route1740 (by decide +kernel)

/-- n = 5127902 (mod 8388608): B = 5907343186 (mod 9663676416), clock 30, endpoint 26314184 + 43046721 z. -/
def route1741 : Chain :=
  ⟨⟨5907343186, 9663676416⟩, 30, [], 30⟩

theorem line1741 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5907343186 9663676416 :=
  path (face J) hinv route1741 (by decide +kernel)

/-- n = 5127920 (mod 8388608): B = 5907363922 (mod 9663676416), clock 30, endpoint 236828483 + 387420489 z. -/
def route1742 : Chain :=
  ⟨⟨5907363922, 9663676416⟩, 30, [], 30⟩

theorem line1742 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5907363922 9663676416 :=
  path (face J) hinv route1742 (by decide +kernel)

/-- n = 5128170 (mod 8388608): B = 5907651922 (mod 9663676416), clock 30, endpoint 710520086 + 1162261467 z. -/
def route1743 : Chain :=
  ⟨⟨5907651922, 9663676416⟩, 30, [], 30⟩

theorem line1743 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5907651922 9663676416 :=
  path (face J) hinv route1743 (by decide +kernel)

/-- n = 5128184 (mod 8388608): B = 5907668050 (mod 9663676416), clock 30, endpoint 2131566077 + 3486784401 z. -/
def route1744 : Chain :=
  ⟨⟨5907668050, 9663676416⟩, 30, [], 30⟩

theorem line1744 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5907668050 9663676416 :=
  path (face J) hinv route1744 (by decide +kernel)

/-- n = 5128936 (mod 8388608): B = 5908534354 (mod 9663676416), clock 30, endpoint 78958469 + 129140163 z. -/
def route1745 : Chain :=
  ⟨⟨5908534354, 9663676416⟩, 30, [], 30⟩

theorem line1745 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5908534354 9663676416 :=
  path (face J) hinv route1745 (by decide +kernel)

/-- n = 5129055 (mod 8388608): B = 5908671442 (mod 9663676416), clock 30, endpoint 236880902 + 387420489 z. -/
def route1746 : Chain :=
  ⟨⟨5908671442, 9663676416⟩, 30, [], 30⟩

theorem line1746 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5908671442 9663676416 :=
  path (face J) hinv route1746 (by decide +kernel)

/-- n = 5129278 (mod 8388608): B = 5908928338 (mod 9663676416), clock 30, endpoint 78963734 + 129140163 z. -/
def route1747 : Chain :=
  ⟨⟨5908928338, 9663676416⟩, 30, [], 30⟩

theorem line1747 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5908928338 9663676416 :=
  path (face J) hinv route1747 (by decide +kernel)

/-- n = 5129550 (mod 8388608): B = 5909241682 (mod 9663676416), clock 30, endpoint 710711288 + 1162261467 z. -/
def route1748 : Chain :=
  ⟨⟨5909241682, 9663676416⟩, 30, [], 30⟩

theorem line1748 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5909241682 9663676416 :=
  path (face J) hinv route1748 (by decide +kernel)

/-- n = 5129762 (mod 8388608): B = 5909485906 (mod 9663676416), clock 30, endpoint 236913554 + 387420489 z. -/
def route1749 : Chain :=
  ⟨⟨5909485906, 9663676416⟩, 30, [], 30⟩

theorem line1749 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5909485906 9663676416 :=
  path (face J) hinv route1749 (by decide +kernel)

/-- n = 5130195 (mod 8388608): B = 5909984722 (mod 9663676416), clock 30, endpoint 236933552 + 387420489 z. -/
def route1750 : Chain :=
  ⟨⟨5909984722, 9663676416⟩, 30, [], 30⟩

theorem line1750 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5909984722 9663676416 :=
  path (face J) hinv route1750 (by decide +kernel)

/-- n = 5130872 (mod 8388608): B = 5910764626 (mod 9663676416), clock 30, endpoint 2132683364 + 3486784401 z. -/
def route1751 : Chain :=
  ⟨⟨5910764626, 9663676416⟩, 30, [], 30⟩

theorem line1751 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5910764626 9663676416 :=
  path (face J) hinv route1751 (by decide +kernel)

/-- n = 5131254 (mod 8388608): B = 5911204690 (mod 9663676416), clock 30, endpoint 78994154 + 129140163 z. -/
def route1752 : Chain :=
  ⟨⟨5911204690, 9663676416⟩, 30, [], 30⟩

theorem line1752 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5911204690 9663676416 :=
  path (face J) hinv route1752 (by decide +kernel)

/-- n = 5131666 (mod 8388608): B = 5911679314 (mod 9663676416), clock 30, endpoint 2133013394 + 3486784401 z. -/
def route1753 : Chain :=
  ⟨⟨5911679314, 9663676416⟩, 30, [], 30⟩

theorem line1753 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5911679314 9663676416 :=
  path (face J) hinv route1753 (by decide +kernel)

/-- n = 5132019 (mod 8388608): B = 5912085970 (mod 9663676416), clock 30, endpoint 237017792 + 387420489 z. -/
def route1754 : Chain :=
  ⟨⟨5912085970, 9663676416⟩, 30, [], 30⟩

theorem line1754 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5912085970 9663676416 :=
  path (face J) hinv route1754 (by decide +kernel)

/-- n = 5132339 (mod 8388608): B = 5912454610 (mod 9663676416), clock 30, endpoint 2133293132 + 3486784401 z. -/
def route1755 : Chain :=
  ⟨⟨5912454610, 9663676416⟩, 30, [], 30⟩

theorem line1755 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5912454610 9663676416 :=
  path (face J) hinv route1755 (by decide +kernel)

/-- n = 5132399 (mod 8388608): B = 5912523730 (mod 9663676416), clock 30, endpoint 237035342 + 387420489 z. -/
def route1756 : Chain :=
  ⟨⟨5912523730, 9663676416⟩, 30, [], 30⟩

theorem line1756 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5912523730 9663676416 :=
  path (face J) hinv route1756 (by decide +kernel)

/-- n = 5132406 (mod 8388608): B = 5912531794 (mod 9663676416), clock 30, endpoint 237035666 + 387420489 z. -/
def route1757 : Chain :=
  ⟨⟨5912531794, 9663676416⟩, 30, [], 30⟩

theorem line1757 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5912531794 9663676416 :=
  path (face J) hinv route1757 (by decide +kernel)

/-- n = 5132895 (mod 8388608): B = 5913095122 (mod 9663676416), clock 30, endpoint 711174746 + 1162261467 z. -/
def route1758 : Chain :=
  ⟨⟨5913095122, 9663676416⟩, 30, [], 30⟩

theorem line1758 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5913095122 9663676416 :=
  path (face J) hinv route1758 (by decide +kernel)

/-- n = 5132997 (mod 8388608): B = 5913212626 (mod 9663676416), clock 30, endpoint 237062963 + 387420489 z. -/
def route1759 : Chain :=
  ⟨⟨5913212626, 9663676416⟩, 30, [], 30⟩

theorem line1759 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5913212626 9663676416 :=
  path (face J) hinv route1759 (by decide +kernel)

/-- n = 5133471 (mod 8388608): B = 5913758674 (mod 9663676416), clock 30, endpoint 237084851 + 387420489 z. -/
def route1760 : Chain :=
  ⟨⟨5913758674, 9663676416⟩, 30, [], 30⟩

theorem line1760 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5913758674 9663676416 :=
  path (face J) hinv route1760 (by decide +kernel)

/-- n = 5133855 (mod 8388608): B = 5914201042 (mod 9663676416), clock 30, endpoint 711307757 + 1162261467 z. -/
def route1761 : Chain :=
  ⟨⟨5914201042, 9663676416⟩, 30, [], 30⟩

theorem line1761 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5914201042 9663676416 :=
  path (face J) hinv route1761 (by decide +kernel)

/-- n = 5133954 (mod 8388608): B = 5914315090 (mod 9663676416), clock 30, endpoint 711321473 + 1162261467 z. -/
def route1762 : Chain :=
  ⟨⟨5914315090, 9663676416⟩, 30, [], 30⟩

theorem line1762 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5914315090 9663676416 :=
  path (face J) hinv route1762 (by decide +kernel)

/-- n = 5133959 (mod 8388608): B = 5914320850 (mod 9663676416), clock 30, endpoint 711322166 + 1162261467 z. -/
def route1763 : Chain :=
  ⟨⟨5914320850, 9663676416⟩, 30, [], 30⟩

theorem line1763 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5914320850 9663676416 :=
  path (face J) hinv route1763 (by decide +kernel)

/-- n = 5134258 (mod 8388608): B = 5914665298 (mod 9663676416), clock 30, endpoint 711363593 + 1162261467 z. -/
def route1764 : Chain :=
  ⟨⟨5914665298, 9663676416⟩, 30, [], 30⟩

theorem line1764 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5914665298 9663676416 :=
  path (face J) hinv route1764 (by decide +kernel)

/-- n = 5134839 (mod 8388608): B = 5915334610 (mod 9663676416), clock 30, endpoint 237148031 + 387420489 z. -/
def route1765 : Chain :=
  ⟨⟨5915334610, 9663676416⟩, 30, [], 30⟩

theorem line1765 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5915334610 9663676416 :=
  path (face J) hinv route1765 (by decide +kernel)

/-- n = 5134995 (mod 8388608): B = 5915514322 (mod 9663676416), clock 30, endpoint 711465707 + 1162261467 z. -/
def route1766 : Chain :=
  ⟨⟨5915514322, 9663676416⟩, 30, [], 30⟩

theorem line1766 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5915514322 9663676416 :=
  path (face J) hinv route1766 (by decide +kernel)

/-- n = 5135066 (mod 8388608): B = 5915596114 (mod 9663676416), clock 30, endpoint 2134426628 + 3486784401 z. -/
def route1767 : Chain :=
  ⟨⟨5915596114, 9663676416⟩, 30, [], 30⟩

theorem line1767 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5915596114 9663676416 :=
  path (face J) hinv route1767 (by decide +kernel)

/-- n = 5135394 (mod 8388608): B = 5915973970 (mod 9663676416), clock 30, endpoint 237173663 + 387420489 z. -/
def route1768 : Chain :=
  ⟨⟨5915973970, 9663676416⟩, 30, [], 30⟩

theorem line1768 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5915973970 9663676416 :=
  path (face J) hinv route1768 (by decide +kernel)

/-- n = 5135439 (mod 8388608): B = 5916025810 (mod 9663676416), clock 30, endpoint 237175742 + 387420489 z. -/
def route1769 : Chain :=
  ⟨⟨5916025810, 9663676416⟩, 30, [], 30⟩

theorem line1769 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5916025810 9663676416 :=
  path (face J) hinv route1769 (by decide +kernel)

/-- n = 5135774 (mod 8388608): B = 5916411730 (mod 9663676416), clock 30, endpoint 237191213 + 387420489 z. -/
def route1770 : Chain :=
  ⟨⟨5916411730, 9663676416⟩, 30, [], 30⟩

theorem line1770 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5916411730 9663676416 :=
  path (face J) hinv route1770 (by decide +kernel)

/-- n = 5136230 (mod 8388608): B = 5916937042 (mod 9663676416), clock 30, endpoint 237212273 + 387420489 z. -/
def route1771 : Chain :=
  ⟨⟨5916937042, 9663676416⟩, 30, [], 30⟩

theorem line1771 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5916937042 9663676416 :=
  path (face J) hinv route1771 (by decide +kernel)

/-- n = 5136467 (mod 8388608): B = 5917210066 (mod 9663676416), clock 30, endpoint 79074407 + 129140163 z. -/
def route1772 : Chain :=
  ⟨⟨5917210066, 9663676416⟩, 30, [], 30⟩

theorem line1772 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5917210066 9663676416 :=
  path (face J) hinv route1772 (by decide +kernel)

/-- n = 5136739 (mod 8388608): B = 5917523410 (mod 9663676416), clock 30, endpoint 237235781 + 387420489 z. -/
def route1773 : Chain :=
  ⟨⟨5917523410, 9663676416⟩, 30, [], 30⟩

theorem line1773 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5917523410 9663676416 :=
  path (face J) hinv route1773 (by decide +kernel)

/-- n = 5136828 (mod 8388608): B = 5917625938 (mod 9663676416), clock 30, endpoint 237239891 + 387420489 z. -/
def route1774 : Chain :=
  ⟨⟨5917625938, 9663676416⟩, 30, [], 30⟩

theorem line1774 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5917625938 9663676416 :=
  path (face J) hinv route1774 (by decide +kernel)

/-- n = 5136909 (mod 8388608): B = 5917719250 (mod 9663676416), clock 30, endpoint 79081211 + 129140163 z. -/
def route1775 : Chain :=
  ⟨⟨5917719250, 9663676416⟩, 30, [], 30⟩

theorem line1775 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5917719250 9663676416 :=
  path (face J) hinv route1775 (by decide +kernel)

/-- n = 5137061 (mod 8388608): B = 5917894354 (mod 9663676416), clock 30, endpoint 79083551 + 129140163 z. -/
def route1776 : Chain :=
  ⟨⟨5917894354, 9663676416⟩, 30, [], 30⟩

theorem line1776 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5917894354 9663676416 :=
  path (face J) hinv route1776 (by decide +kernel)

/-- n = 5137347 (mod 8388608): B = 5918223826 (mod 9663676416), clock 30, endpoint 237263861 + 387420489 z. -/
def route1777 : Chain :=
  ⟨⟨5918223826, 9663676416⟩, 30, [], 30⟩

theorem line1777 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5918223826 9663676416 :=
  path (face J) hinv route1777 (by decide +kernel)

/-- n = 5137458 (mod 8388608): B = 5918351698 (mod 9663676416), clock 30, endpoint 6406262642 + 10460353203 z. -/
def route1778 : Chain :=
  ⟨⟨5918351698, 9663676416⟩, 30, [], 30⟩

theorem line1778 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5918351698 9663676416 :=
  path (face J) hinv route1778 (by decide +kernel)

/-- n = 5137491 (mod 8388608): B = 5918389714 (mod 9663676416), clock 30, endpoint 237270512 + 387420489 z. -/
def route1779 : Chain :=
  ⟨⟨5918389714, 9663676416⟩, 30, [], 30⟩

theorem line1779 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5918389714 9663676416 :=
  path (face J) hinv route1779 (by decide +kernel)

/-- n = 5138598 (mod 8388608): B = 5919664978 (mod 9663676416), clock 30, endpoint 6407684192 + 10460353203 z. -/
def route1780 : Chain :=
  ⟨⟨5919664978, 9663676416⟩, 30, [], 30⟩

theorem line1780 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5919664978 9663676416 :=
  path (face J) hinv route1780 (by decide +kernel)

/-- n = 5138999 (mod 8388608): B = 5920126930 (mod 9663676416), clock 30, endpoint 79113386 + 129140163 z. -/
def route1781 : Chain :=
  ⟨⟨5920126930, 9663676416⟩, 30, [], 30⟩

theorem line1781 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5920126930 9663676416 :=
  path (face J) hinv route1781 (by decide +kernel)

/-- n = 5139113 (mod 8388608): B = 5920258258 (mod 9663676416), clock 30, endpoint 79115141 + 129140163 z. -/
def route1782 : Chain :=
  ⟨⟨5920258258, 9663676416⟩, 30, [], 30⟩

theorem line1782 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5920258258 9663676416 :=
  path (face J) hinv route1782 (by decide +kernel)

/-- n = 5139574 (mod 8388608): B = 5920789330 (mod 9663676416), clock 30, endpoint 237366713 + 387420489 z. -/
def route1783 : Chain :=
  ⟨⟨5920789330, 9663676416⟩, 30, [], 30⟩

theorem line1783 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5920789330 9663676416 :=
  path (face J) hinv route1783 (by decide +kernel)

/-- n = 5139683 (mod 8388608): B = 5920914898 (mod 9663676416), clock 30, endpoint 79123916 + 129140163 z. -/
def route1784 : Chain :=
  ⟨⟨5920914898, 9663676416⟩, 30, [], 30⟩

theorem line1784 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5920914898 9663676416 :=
  path (face J) hinv route1784 (by decide +kernel)

/-- n = 5139688 (mod 8388608): B = 5920920658 (mod 9663676416), clock 30, endpoint 237371978 + 387420489 z. -/
def route1785 : Chain :=
  ⟨⟨5920920658, 9663676416⟩, 30, [], 30⟩

theorem line1785 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5920920658 9663676416 :=
  path (face J) hinv route1785 (by decide +kernel)

/-- n = 5139797 (mod 8388608): B = 5921046226 (mod 9663676416), clock 30, endpoint 79125671 + 129140163 z. -/
def route1786 : Chain :=
  ⟨⟨5921046226, 9663676416⟩, 30, [], 30⟩

theorem line1786 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5921046226 9663676416 :=
  path (face J) hinv route1786 (by decide +kernel)

/-- n = 5140046 (mod 8388608): B = 5921333074 (mod 9663676416), clock 30, endpoint 2136496601 + 3486784401 z. -/
def route1787 : Chain :=
  ⟨⟨5921333074, 9663676416⟩, 30, [], 30⟩

theorem line1787 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5921333074 9663676416 :=
  path (face J) hinv route1787 (by decide +kernel)

/-- n = 5140578 (mod 8388608): B = 5921945938 (mod 9663676416), clock 30, endpoint 2136717731 + 3486784401 z. -/
def route1788 : Chain :=
  ⟨⟨5921945938, 9663676416⟩, 30, [], 30⟩

theorem line1788 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5921945938 9663676416 :=
  path (face J) hinv route1788 (by decide +kernel)

/-- n = 5140904 (mod 8388608): B = 5922321490 (mod 9663676416), clock 30, endpoint 237428138 + 387420489 z. -/
def route1789 : Chain :=
  ⟨⟨5922321490, 9663676416⟩, 30, [], 30⟩

theorem line1789 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5922321490 9663676416 :=
  path (face J) hinv route1789 (by decide +kernel)

/-- n = 5140942 (mod 8388608): B = 5922365266 (mod 9663676416), clock 30, endpoint 237429893 + 387420489 z. -/
def route1790 : Chain :=
  ⟨⟨5922365266, 9663676416⟩, 30, [], 30⟩

theorem line1790 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5922365266 9663676416 :=
  path (face J) hinv route1790 (by decide +kernel)

/-- n = 5141290 (mod 8388608): B = 5922766162 (mod 9663676416), clock 30, endpoint 2137013678 + 3486784401 z. -/
def route1791 : Chain :=
  ⟨⟨5922766162, 9663676416⟩, 30, [], 30⟩

theorem line1791 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5922766162 9663676416 :=
  path (face J) hinv route1791 (by decide +kernel)

/-- n = 5141507 (mod 8388608): B = 5923016146 (mod 9663676416), clock 30, endpoint 79151996 + 129140163 z. -/
def route1792 : Chain :=
  ⟨⟨5923016146, 9663676416⟩, 30, [], 30⟩

theorem line1792 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5923016146 9663676416 :=
  path (face J) hinv route1792 (by decide +kernel)

/-- n = 5141558 (mod 8388608): B = 5923074898 (mod 9663676416), clock 30, endpoint 237458342 + 387420489 z. -/
def route1793 : Chain :=
  ⟨⟨5923074898, 9663676416⟩, 30, [], 30⟩

theorem line1793 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5923074898 9663676416 :=
  path (face J) hinv route1793 (by decide +kernel)

/-- n = 5141710 (mod 8388608): B = 5923250002 (mod 9663676416), clock 30, endpoint 237465362 + 387420489 z. -/
def route1794 : Chain :=
  ⟨⟨5923250002, 9663676416⟩, 30, [], 30⟩

theorem line1794 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5923250002 9663676416 :=
  path (face J) hinv route1794 (by decide +kernel)

/-- n = 5141861 (mod 8388608): B = 5923423954 (mod 9663676416), clock 30, endpoint 237472337 + 387420489 z. -/
def route1795 : Chain :=
  ⟨⟨5923423954, 9663676416⟩, 30, [], 30⟩

theorem line1795 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5923423954 9663676416 :=
  path (face J) hinv route1795 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth23K
