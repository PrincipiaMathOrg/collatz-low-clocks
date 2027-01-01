import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,1) depth 17: 450 merged classes

Row (2,1) is `B = 82 + 1152 n` (mali's V J map n-70e7a5cbda).
Depth <= 16 merged classes were formalized separately
(UnifiedMergedRow1, UnifiedMergedRow1Depth13, UnifiedMergedRow1Depth14,
UnifiedMergedRow1Depth15, UnifiedMergedRow1Depth16); these are the
minimal equal-clock merged classes at depth 17:
n = 398, 639, 753, 1272, 1555, 2164, 3111, 3653, 3654, 3845, 3892, 3919, 3966, 3984, 4271, 4487, 5523, 5603, 6067, 7478, 7557, 8046, 8455, 8510, 8559, 8914, 9125, 9866, 9970, 10238, 10242, 10462, 10479, 12114, 12183, 12895, 13458, 13539, 13815, 13922, 13983, 13997, 14547, 14657, 14931, 15392, 15463, 15573, 15847, 16151, 16453, 17043, 17093, 17202, 17204, 17208, 17831, 18674, 18808, 19238, 19294, 19669, 19934, 20186, 20245, 20543, 21510, 21630, 22632, 22701, 22974, 23141, 23379, 24718, 24855, 25303, 25573, 25747, 25912, 25991, 26367, 26495, 26670, 27475, 27567, 27671, 27827, 28239, 28400, 28401, 28693, 28782, 28805, 29133, 29747, 30328, 30706, 30847, 30949, 31301, 31384, 31791, 32087, 32191, 32258, 32307, 32431, 32575, 33826, 34127, 34558, 34579, 34630, 35711, 35798, 35807, 36143, 36187, 36207, 36261, 36335, 36510, 37215, 37511, 37944, 38354, 38510, 38567, 38726, 38863, 38867, 39032, 39807, 40165, 40174, 40555, 40687, 40787, 41009, 41258, 41390, 41577, 41703, 42303, 42419, 43205, 43390, 43558, 43847, 45311, 45539, 45551, 45881, 46215, 46538, 46734, 47345, 47412, 47510, 47943, 48295, 48980, 49592, 49647, 49966, 50215, 50405, 50793, 50839, 50952, 51230, 51341, 51653, 51767, 52038, 52606, 52775, 53043, 53102, 53807, 53911, 54119, 54131, 55026, 55151, 55475, 55709, 55749, 55887, 55941, 56005, 56574, 56955, 56978, 57087, 57191, 57462, 57591, 57669, 57765, 57875, 58029, 58663, 58712, 59090, 59121, 59331, 59831, 59943, 60176, 60367, 61033, 61255, 61943, 62099, 62264, 62615, 62639, 62664, 62723, 62739, 62887, 63447, 63582, 63966, 64435, 65272, 65779, 65891, 65895, 65950, 66163, 66391, 66451, 66515, 66643, 66807, 66927, 67416, 67639, 68503, 68660, 68662, 68818, 68953, 69783, 69957, 70482, 70641, 70995, 71206, 71698, 71783, 72109, 72432, 72455, 72616, 72663, 72727, 73063, 73701, 73866, 73976, 74110, 75384, 75567, 75859, 75891, 75943, 76358, 76463, 76846, 77015, 77042, 77363, 77445, 79287, 79448, 79589, 79736, 79955, 80274, 80310, 80694, 80835, 81098, 81159, 81173, 81797, 81833, 82246, 82289, 82567, 82570, 82903, 83406, 83410, 83653, 83814, 83816, 83926, 84115, 84280, 84325, 84783, 85056, 85269, 85459, 85630, 85847, 86008, 86574, 86607, 86686, 86919, 86982, 88311, 88409, 88494, 89822, 90150, 90217, 90422, 90431, 90455, 90885, 91013, 91096, 91463, 91966, 92947, 93191, 93415, 94334, 94602, 95109, 95464, 95813, 95848, 96062, 96258, 96414, 96823, 96941, 97235, 97400, 97559, 98334, 98967, 99080, 99249, 99648, 99831, 100142, 100267, 100894, 101926, 102238, 102247, 102319, 102887, 103380, 103768, 104006, 104463, 104583, 104962, 105310, 105471, 105576, 105829, 105855, 105875, 105927, 106287, 106771, 106782, 107154, 107285, 108062, 108409, 108486, 109374, 109678, 109893, 109923, 110328, 110459, 110734, 111006, 111011, 111287, 111465, 112878, 113714, 114014, 114222, 114303, 115091, 115311, 115695, 116503, 116882, 116994, 117125, 117511, 117583, 117807, 117966, 118082, 118234, 118399, 118751, 118802, 118922, 119160, 119438, 119463, 119902, 120574, 120671, 120963, 121182, 121679, 122602, 123227, 123231, 124019, 124062, 124143, 124387, 124483, 125094, 125316, 125719, 125784, 126343, 126511, 126617, 128239, 128376, 128435, 128642, 129278, 129791, 130245, 130450, 130463, 130686, 130868 (mod 131072).
Arms `B` and `9B-1` meet at equal clock 24, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 450/131072 of row parameter,
pairwise disjoint, disjoint from depth <= 16 classes and from mali's
largest paid row-1 class `n = 121 (mod 512)` (none is a largest
subclass). Ternary overlap not computed, no net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow1Depth17
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 398 (mod 131072): B = 458578 (mod 150994944), clock 24, endpoint 130736 + 43046721 z. -/
def route0 : Chain :=
  ⟨⟨458578, 150994944⟩, 24, [], 24⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 458578 150994944 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 639 (mod 131072): B = 736210 (mod 150994944), clock 24, endpoint 23321 + 4782969 z. -/
def route1 : Chain :=
  ⟨⟨736210, 150994944⟩, 24, [], 24⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 736210 150994944 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 753 (mod 131072): B = 867538 (mod 150994944), clock 24, endpoint 82442 + 14348907 z. -/
def route2 : Chain :=
  ⟨⟨867538, 150994944⟩, 24, [], 24⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 867538 150994944 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1272 (mod 131072): B = 1465426 (mod 150994944), clock 24, endpoint 139259 + 14348907 z. -/
def route3 : Chain :=
  ⟨⟨1465426, 150994944⟩, 24, [], 24⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1465426 150994944 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 1555 (mod 131072): B = 1791442 (mod 150994944), clock 24, endpoint 56747 + 4782969 z. -/
def route4 : Chain :=
  ⟨⟨1791442, 150994944⟩, 24, [], 24⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1791442 150994944 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 2164 (mod 131072): B = 2493010 (mod 150994944), clock 24, endpoint 236909 + 14348907 z. -/
def route5 : Chain :=
  ⟨⟨2493010, 150994944⟩, 24, [], 24⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2493010 150994944 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 3111 (mod 131072): B = 3583954 (mod 150994944), clock 24, endpoint 3065222 + 129140163 z. -/
def route6 : Chain :=
  ⟨⟨3583954, 150994944⟩, 24, [], 24⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3583954 150994944 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 3653 (mod 131072): B = 4208338 (mod 150994944), clock 24, endpoint 399917 + 14348907 z. -/
def route7 : Chain :=
  ⟨⟨4208338, 150994944⟩, 24, [], 24⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4208338 150994944 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 3654 (mod 131072): B = 4209490 (mod 150994944), clock 24, endpoint 400025 + 14348907 z. -/
def route8 : Chain :=
  ⟨⟨4209490, 150994944⟩, 24, [], 24⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4209490 150994944 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 3845 (mod 131072): B = 4429522 (mod 150994944), clock 24, endpoint 140312 + 4782969 z. -/
def route9 : Chain :=
  ⟨⟨4429522, 150994944⟩, 24, [], 24⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4429522 150994944 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 3892 (mod 131072): B = 4483666 (mod 150994944), clock 24, endpoint 426080 + 14348907 z. -/
def route10 : Chain :=
  ⟨⟨4483666, 150994944⟩, 24, [], 24⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4483666 150994944 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 3919 (mod 131072): B = 4514770 (mod 150994944), clock 24, endpoint 143012 + 4782969 z. -/
def route11 : Chain :=
  ⟨⟨4514770, 150994944⟩, 24, [], 24⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4514770 150994944 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 3966 (mod 131072): B = 4568914 (mod 150994944), clock 24, endpoint 3907622 + 129140163 z. -/
def route12 : Chain :=
  ⟨⟨4568914, 150994944⟩, 24, [], 24⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4568914 150994944 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 3984 (mod 131072): B = 4589650 (mod 150994944), clock 24, endpoint 436151 + 14348907 z. -/
def route13 : Chain :=
  ⟨⟨4589650, 150994944⟩, 24, [], 24⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4589650 150994944 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 4271 (mod 131072): B = 4920274 (mod 150994944), clock 24, endpoint 467570 + 14348907 z. -/
def route14 : Chain :=
  ⟨⟨4920274, 150994944⟩, 24, [], 24⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4920274 150994944 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 4487 (mod 131072): B = 5169106 (mod 150994944), clock 24, endpoint 163739 + 4782969 z. -/
def route15 : Chain :=
  ⟨⟨5169106, 150994944⟩, 24, [], 24⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5169106 150994944 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 5523 (mod 131072): B = 6362578 (mod 150994944), clock 24, endpoint 604631 + 14348907 z. -/
def route16 : Chain :=
  ⟨⟨6362578, 150994944⟩, 24, [], 24⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6362578 150994944 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 5603 (mod 131072): B = 6454738 (mod 150994944), clock 24, endpoint 204464 + 4782969 z. -/
def route17 : Chain :=
  ⟨⟨6454738, 150994944⟩, 24, [], 24⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6454738 150994944 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 6067 (mod 131072): B = 6989266 (mod 150994944), clock 24, endpoint 664184 + 14348907 z. -/
def route18 : Chain :=
  ⟨⟨6989266, 150994944⟩, 24, [], 24⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6989266 150994944 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 7478 (mod 131072): B = 8614738 (mod 150994944), clock 24, endpoint 818651 + 14348907 z. -/
def route19 : Chain :=
  ⟨⟨8614738, 150994944⟩, 24, [], 24⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8614738 150994944 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 7557 (mod 131072): B = 8705746 (mod 150994944), clock 24, endpoint 827300 + 14348907 z. -/
def route20 : Chain :=
  ⟨⟨8705746, 150994944⟩, 24, [], 24⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8705746 150994944 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 8046 (mod 131072): B = 9269074 (mod 150994944), clock 24, endpoint 880832 + 14348907 z. -/
def route21 : Chain :=
  ⟨⟨9269074, 150994944⟩, 24, [], 24⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9269074 150994944 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 8455 (mod 131072): B = 9740242 (mod 150994944), clock 24, endpoint 925607 + 14348907 z. -/
def route22 : Chain :=
  ⟨⟨9740242, 150994944⟩, 24, [], 24⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9740242 150994944 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 8510 (mod 131072): B = 9803602 (mod 150994944), clock 24, endpoint 931628 + 14348907 z. -/
def route23 : Chain :=
  ⟨⟨9803602, 150994944⟩, 24, [], 24⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9803602 150994944 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 8559 (mod 131072): B = 9860050 (mod 150994944), clock 24, endpoint 936992 + 14348907 z. -/
def route24 : Chain :=
  ⟨⟨9860050, 150994944⟩, 24, [], 24⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9860050 150994944 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 8914 (mod 131072): B = 10269010 (mod 150994944), clock 24, endpoint 2927564 + 43046721 z. -/
def route25 : Chain :=
  ⟨⟨10269010, 150994944⟩, 24, [], 24⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10269010 150994944 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 9125 (mod 131072): B = 10512082 (mod 150994944), clock 24, endpoint 998954 + 14348907 z. -/
def route26 : Chain :=
  ⟨⟨10512082, 150994944⟩, 24, [], 24⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10512082 150994944 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 9866 (mod 131072): B = 11365714 (mod 150994944), clock 24, endpoint 1080074 + 14348907 z. -/
def route27 : Chain :=
  ⟨⟨11365714, 150994944⟩, 24, [], 24⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11365714 150994944 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 9970 (mod 131072): B = 11485522 (mod 150994944), clock 24, endpoint 1091459 + 14348907 z. -/
def route28 : Chain :=
  ⟨⟨11485522, 150994944⟩, 24, [], 24⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11485522 150994944 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 10238 (mod 131072): B = 11794258 (mod 150994944), clock 24, endpoint 3362393 + 43046721 z. -/
def route29 : Chain :=
  ⟨⟨11794258, 150994944⟩, 24, [], 24⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11794258 150994944 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 10242 (mod 131072): B = 11798866 (mod 150994944), clock 24, endpoint 3363707 + 43046721 z. -/
def route30 : Chain :=
  ⟨⟨11798866, 150994944⟩, 24, [], 24⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11798866 150994944 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 10462 (mod 131072): B = 12052306 (mod 150994944), clock 24, endpoint 30923633 + 387420489 z. -/
def route31 : Chain :=
  ⟨⟨12052306, 150994944⟩, 24, [], 24⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12052306 150994944 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 10479 (mod 131072): B = 12071890 (mod 150994944), clock 24, endpoint 382394 + 4782969 z. -/
def route32 : Chain :=
  ⟨⟨12071890, 150994944⟩, 24, [], 24⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12071890 150994944 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 12114 (mod 131072): B = 13955410 (mod 150994944), clock 24, endpoint 1326170 + 14348907 z. -/
def route33 : Chain :=
  ⟨⟨13955410, 150994944⟩, 24, [], 24⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13955410 150994944 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 12183 (mod 131072): B = 14034898 (mod 150994944), clock 24, endpoint 444575 + 4782969 z. -/
def route34 : Chain :=
  ⟨⟨14034898, 150994944⟩, 24, [], 24⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14034898 150994944 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 12895 (mod 131072): B = 14855122 (mod 150994944), clock 24, endpoint 4235006 + 43046721 z. -/
def route35 : Chain :=
  ⟨⟨14855122, 150994944⟩, 24, [], 24⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14855122 150994944 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 13458 (mod 131072): B = 15503698 (mod 150994944), clock 24, endpoint 13259720 + 129140163 z. -/
def route36 : Chain :=
  ⟨⟨15503698, 150994944⟩, 24, [], 24⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15503698 150994944 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 13539 (mod 131072): B = 15597010 (mod 150994944), clock 24, endpoint 494057 + 4782969 z. -/
def route37 : Chain :=
  ⟨⟨15597010, 150994944⟩, 24, [], 24⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15597010 150994944 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 13815 (mod 131072): B = 15914962 (mod 150994944), clock 24, endpoint 4537154 + 43046721 z. -/
def route38 : Chain :=
  ⟨⟨15914962, 150994944⟩, 24, [], 24⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15914962 150994944 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 13922 (mod 131072): B = 16038226 (mod 150994944), clock 24, endpoint 1524098 + 14348907 z. -/
def route39 : Chain :=
  ⟨⟨16038226, 150994944⟩, 24, [], 24⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16038226 150994944 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 13983 (mod 131072): B = 16108498 (mod 150994944), clock 24, endpoint 1530776 + 14348907 z. -/
def route40 : Chain :=
  ⟨⟨16108498, 150994944⟩, 24, [], 24⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16108498 150994944 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 13997 (mod 131072): B = 16124626 (mod 150994944), clock 24, endpoint 510770 + 4782969 z. -/
def route41 : Chain :=
  ⟨⟨16124626, 150994944⟩, 24, [], 24⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16124626 150994944 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 14547 (mod 131072): B = 16758226 (mod 150994944), clock 24, endpoint 530840 + 4782969 z. -/
def route42 : Chain :=
  ⟨⟨16758226, 150994944⟩, 24, [], 24⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16758226 150994944 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 14657 (mod 131072): B = 16884946 (mod 150994944), clock 24, endpoint 534854 + 4782969 z. -/
def route43 : Chain :=
  ⟨⟨16884946, 150994944⟩, 24, [], 24⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16884946 150994944 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 14931 (mod 131072): B = 17200594 (mod 150994944), clock 24, endpoint 544853 + 4782969 z. -/
def route44 : Chain :=
  ⟨⟨17200594, 150994944⟩, 24, [], 24⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17200594 150994944 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 15392 (mod 131072): B = 17731666 (mod 150994944), clock 24, endpoint 1685024 + 14348907 z. -/
def route45 : Chain :=
  ⟨⟨17731666, 150994944⟩, 24, [], 24⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17731666 150994944 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 15463 (mod 131072): B = 17813458 (mod 150994944), clock 24, endpoint 564266 + 4782969 z. -/
def route46 : Chain :=
  ⟨⟨17813458, 150994944⟩, 24, [], 24⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17813458 150994944 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 15573 (mod 131072): B = 17940178 (mod 150994944), clock 24, endpoint 568280 + 4782969 z. -/
def route47 : Chain :=
  ⟨⟨17940178, 150994944⟩, 24, [], 24⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17940178 150994944 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 15847 (mod 131072): B = 18255826 (mod 150994944), clock 24, endpoint 578279 + 4782969 z. -/
def route48 : Chain :=
  ⟨⟨18255826, 150994944⟩, 24, [], 24⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18255826 150994944 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 16151 (mod 131072): B = 18606034 (mod 150994944), clock 24, endpoint 1768115 + 14348907 z. -/
def route49 : Chain :=
  ⟨⟨18606034, 150994944⟩, 24, [], 24⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18606034 150994944 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 16453 (mod 131072): B = 18953938 (mod 150994944), clock 24, endpoint 5403530 + 43046721 z. -/
def route50 : Chain :=
  ⟨⟨18953938, 150994944⟩, 24, [], 24⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18953938 150994944 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 17043 (mod 131072): B = 19633618 (mod 150994944), clock 24, endpoint 1865765 + 14348907 z. -/
def route51 : Chain :=
  ⟨⟨19633618, 150994944⟩, 24, [], 24⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19633618 150994944 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 17093 (mod 131072): B = 19691218 (mod 150994944), clock 24, endpoint 623747 + 4782969 z. -/
def route52 : Chain :=
  ⟨⟨19691218, 150994944⟩, 24, [], 24⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19691218 150994944 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 17202 (mod 131072): B = 19816786 (mod 150994944), clock 24, endpoint 1883171 + 14348907 z. -/
def route53 : Chain :=
  ⟨⟨19816786, 150994944⟩, 24, [], 24⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19816786 150994944 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 17204 (mod 131072): B = 19819090 (mod 150994944), clock 24, endpoint 627797 + 4782969 z. -/
def route54 : Chain :=
  ⟨⟨19819090, 150994944⟩, 24, [], 24⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19819090 150994944 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 17208 (mod 131072): B = 19823698 (mod 150994944), clock 24, endpoint 1883828 + 14348907 z. -/
def route55 : Chain :=
  ⟨⟨19823698, 150994944⟩, 24, [], 24⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19823698 150994944 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 17831 (mod 131072): B = 20541394 (mod 150994944), clock 24, endpoint 1952030 + 14348907 z. -/
def route56 : Chain :=
  ⟨⟨20541394, 150994944⟩, 24, [], 24⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 20541394 150994944 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 18674 (mod 131072): B = 21512530 (mod 150994944), clock 24, endpoint 2044316 + 14348907 z. -/
def route57 : Chain :=
  ⟨⟨21512530, 150994944⟩, 24, [], 24⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21512530 150994944 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 18808 (mod 131072): B = 21666898 (mod 150994944), clock 24, endpoint 2058986 + 14348907 z. -/
def route58 : Chain :=
  ⟨⟨21666898, 150994944⟩, 24, [], 24⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 21666898 150994944 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 19238 (mod 131072): B = 22162258 (mod 150994944), clock 24, endpoint 702020 + 4782969 z. -/
def route59 : Chain :=
  ⟨⟨22162258, 150994944⟩, 24, [], 24⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22162258 150994944 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 19294 (mod 131072): B = 22226770 (mod 150994944), clock 24, endpoint 6336569 + 43046721 z. -/
def route60 : Chain :=
  ⟨⟨22226770, 150994944⟩, 24, [], 24⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22226770 150994944 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 19669 (mod 131072): B = 22658770 (mod 150994944), clock 24, endpoint 2153243 + 14348907 z. -/
def route61 : Chain :=
  ⟨⟨22658770, 150994944⟩, 24, [], 24⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22658770 150994944 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 19934 (mod 131072): B = 22964050 (mod 150994944), clock 24, endpoint 727418 + 4782969 z. -/
def route62 : Chain :=
  ⟨⟨22964050, 150994944⟩, 24, [], 24⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 22964050 150994944 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 20186 (mod 131072): B = 23254354 (mod 150994944), clock 24, endpoint 6629519 + 43046721 z. -/
def route63 : Chain :=
  ⟨⟨23254354, 150994944⟩, 24, [], 24⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23254354 150994944 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 20245 (mod 131072): B = 23322322 (mod 150994944), clock 24, endpoint 738767 + 4782969 z. -/
def route64 : Chain :=
  ⟨⟨23322322, 150994944⟩, 24, [], 24⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23322322 150994944 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 20543 (mod 131072): B = 23665618 (mod 150994944), clock 24, endpoint 2248922 + 14348907 z. -/
def route65 : Chain :=
  ⟨⟨23665618, 150994944⟩, 24, [], 24⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 23665618 150994944 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 21510 (mod 131072): B = 24779602 (mod 150994944), clock 24, endpoint 784928 + 4782969 z. -/
def route66 : Chain :=
  ⟨⟨24779602, 150994944⟩, 24, [], 24⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24779602 150994944 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 21630 (mod 131072): B = 24917842 (mod 150994944), clock 24, endpoint 2367920 + 14348907 z. -/
def route67 : Chain :=
  ⟨⟨24917842, 150994944⟩, 24, [], 24⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 24917842 150994944 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 22632 (mod 131072): B = 26072146 (mod 150994944), clock 24, endpoint 2477612 + 14348907 z. -/
def route68 : Chain :=
  ⟨⟨26072146, 150994944⟩, 24, [], 24⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26072146 150994944 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 22701 (mod 131072): B = 26151634 (mod 150994944), clock 24, endpoint 828389 + 4782969 z. -/
def route69 : Chain :=
  ⟨⟨26151634, 150994944⟩, 24, [], 24⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26151634 150994944 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 22974 (mod 131072): B = 26466130 (mod 150994944), clock 24, endpoint 2515052 + 14348907 z. -/
def route70 : Chain :=
  ⟨⟨26466130, 150994944⟩, 24, [], 24⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26466130 150994944 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 23141 (mod 131072): B = 26658514 (mod 150994944), clock 24, endpoint 844445 + 4782969 z. -/
def route71 : Chain :=
  ⟨⟨26658514, 150994944⟩, 24, [], 24⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26658514 150994944 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 23379 (mod 131072): B = 26932690 (mod 150994944), clock 24, endpoint 853130 + 4782969 z. -/
def route72 : Chain :=
  ⟨⟨26932690, 150994944⟩, 24, [], 24⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 26932690 150994944 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 24718 (mod 131072): B = 28475218 (mod 150994944), clock 24, endpoint 8117921 + 43046721 z. -/
def route73 : Chain :=
  ⟨⟨28475218, 150994944⟩, 24, [], 24⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28475218 150994944 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 24855 (mod 131072): B = 28633042 (mod 150994944), clock 24, endpoint 2720972 + 14348907 z. -/
def route74 : Chain :=
  ⟨⟨28633042, 150994944⟩, 24, [], 24⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 28633042 150994944 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 25303 (mod 131072): B = 29149138 (mod 150994944), clock 24, endpoint 923339 + 4782969 z. -/
def route75 : Chain :=
  ⟨⟨29149138, 150994944⟩, 24, [], 24⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29149138 150994944 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 25573 (mod 131072): B = 29460178 (mod 150994944), clock 24, endpoint 8398721 + 43046721 z. -/
def route76 : Chain :=
  ⟨⟨29460178, 150994944⟩, 24, [], 24⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29460178 150994944 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 25747 (mod 131072): B = 29660626 (mod 150994944), clock 24, endpoint 2818622 + 14348907 z. -/
def route77 : Chain :=
  ⟨⟨29660626, 150994944⟩, 24, [], 24⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29660626 150994944 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 25912 (mod 131072): B = 29850706 (mod 150994944), clock 24, endpoint 2836685 + 14348907 z. -/
def route78 : Chain :=
  ⟨⟨29850706, 150994944⟩, 24, [], 24⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29850706 150994944 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 25991 (mod 131072): B = 29941714 (mod 150994944), clock 24, endpoint 2845334 + 14348907 z. -/
def route79 : Chain :=
  ⟨⟨29941714, 150994944⟩, 24, [], 24⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 29941714 150994944 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 26367 (mod 131072): B = 30374866 (mod 150994944), clock 24, endpoint 8659487 + 43046721 z. -/
def route80 : Chain :=
  ⟨⟨30374866, 150994944⟩, 24, [], 24⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30374866 150994944 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 26495 (mod 131072): B = 30522322 (mod 150994944), clock 24, endpoint 8701526 + 43046721 z. -/
def route81 : Chain :=
  ⟨⟨30522322, 150994944⟩, 24, [], 24⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30522322 150994944 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 26670 (mod 131072): B = 30723922 (mod 150994944), clock 24, endpoint 8758997 + 43046721 z. -/
def route82 : Chain :=
  ⟨⟨30723922, 150994944⟩, 24, [], 24⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 30723922 150994944 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 27475 (mod 131072): B = 31651282 (mod 150994944), clock 24, endpoint 3007793 + 14348907 z. -/
def route83 : Chain :=
  ⟨⟨31651282, 150994944⟩, 24, [], 24⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31651282 150994944 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 27567 (mod 131072): B = 31757266 (mod 150994944), clock 24, endpoint 3017864 + 14348907 z. -/
def route84 : Chain :=
  ⟨⟨31757266, 150994944⟩, 24, [], 24⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31757266 150994944 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 27671 (mod 131072): B = 31877074 (mod 150994944), clock 24, endpoint 3029249 + 14348907 z. -/
def route85 : Chain :=
  ⟨⟨31877074, 150994944⟩, 24, [], 24⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 31877074 150994944 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 27827 (mod 131072): B = 32056786 (mod 150994944), clock 24, endpoint 9138980 + 43046721 z. -/
def route86 : Chain :=
  ⟨⟨32056786, 150994944⟩, 24, [], 24⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32056786 150994944 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 28239 (mod 131072): B = 32531410 (mod 150994944), clock 24, endpoint 3091430 + 14348907 z. -/
def route87 : Chain :=
  ⟨⟨32531410, 150994944⟩, 24, [], 24⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32531410 150994944 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 28400 (mod 131072): B = 32716882 (mod 150994944), clock 24, endpoint 1036352 + 4782969 z. -/
def route88 : Chain :=
  ⟨⟨32716882, 150994944⟩, 24, [], 24⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32716882 150994944 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 28401 (mod 131072): B = 32718034 (mod 150994944), clock 24, endpoint 9327494 + 43046721 z. -/
def route89 : Chain :=
  ⟨⟨32718034, 150994944⟩, 24, [], 24⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 32718034 150994944 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 28693 (mod 131072): B = 33054418 (mod 150994944), clock 24, endpoint 1047044 + 4782969 z. -/
def route90 : Chain :=
  ⟨⟨33054418, 150994944⟩, 24, [], 24⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33054418 150994944 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 28782 (mod 131072): B = 33156946 (mod 150994944), clock 24, endpoint 9452621 + 43046721 z. -/
def route91 : Chain :=
  ⟨⟨33156946, 150994944⟩, 24, [], 24⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33156946 150994944 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 28805 (mod 131072): B = 33183442 (mod 150994944), clock 24, endpoint 3153392 + 14348907 z. -/
def route92 : Chain :=
  ⟨⟨33183442, 150994944⟩, 24, [], 24⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33183442 150994944 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 29133 (mod 131072): B = 33561298 (mod 150994944), clock 24, endpoint 1063100 + 4782969 z. -/
def route93 : Chain :=
  ⟨⟨33561298, 150994944⟩, 24, [], 24⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 33561298 150994944 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 29747 (mod 131072): B = 34268626 (mod 150994944), clock 24, endpoint 9769547 + 43046721 z. -/
def route94 : Chain :=
  ⟨⟨34268626, 150994944⟩, 24, [], 24⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34268626 150994944 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 30328 (mod 131072): B = 34937938 (mod 150994944), clock 24, endpoint 3320120 + 14348907 z. -/
def route95 : Chain :=
  ⟨⟨34937938, 150994944⟩, 24, [], 24⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 34937938 150994944 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 30706 (mod 131072): B = 35373394 (mod 150994944), clock 24, endpoint 10084502 + 43046721 z. -/
def route96 : Chain :=
  ⟨⟨35373394, 150994944⟩, 24, [], 24⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35373394 150994944 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 30847 (mod 131072): B = 35535826 (mod 150994944), clock 24, endpoint 3376937 + 14348907 z. -/
def route97 : Chain :=
  ⟨⟨35535826, 150994944⟩, 24, [], 24⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35535826 150994944 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 30949 (mod 131072): B = 35653330 (mod 150994944), clock 24, endpoint 3388103 + 14348907 z. -/
def route98 : Chain :=
  ⟨⟨35653330, 150994944⟩, 24, [], 24⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 35653330 150994944 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 31301 (mod 131072): B = 36058834 (mod 150994944), clock 24, endpoint 380738 + 1594323 z. -/
def route99 : Chain :=
  ⟨⟨36058834, 150994944⟩, 24, [], 24⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36058834 150994944 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 31384 (mod 131072): B = 36154450 (mod 150994944), clock 24, endpoint 10307171 + 43046721 z. -/
def route100 : Chain :=
  ⟨⟨36154450, 150994944⟩, 24, [], 24⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36154450 150994944 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 31791 (mod 131072): B = 36623314 (mod 150994944), clock 24, endpoint 10440839 + 43046721 z. -/
def route101 : Chain :=
  ⟨⟨36623314, 150994944⟩, 24, [], 24⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36623314 150994944 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 32087 (mod 131072): B = 36964306 (mod 150994944), clock 24, endpoint 3512684 + 14348907 z. -/
def route102 : Chain :=
  ⟨⟨36964306, 150994944⟩, 24, [], 24⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 36964306 150994944 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 32191 (mod 131072): B = 37084114 (mod 150994944), clock 24, endpoint 3524069 + 14348907 z. -/
def route103 : Chain :=
  ⟨⟨37084114, 150994944⟩, 24, [], 24⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37084114 150994944 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 32258 (mod 131072): B = 37161298 (mod 150994944), clock 24, endpoint 3531404 + 14348907 z. -/
def route104 : Chain :=
  ⟨⟨37161298, 150994944⟩, 24, [], 24⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37161298 150994944 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 32307 (mod 131072): B = 37217746 (mod 150994944), clock 24, endpoint 3536768 + 14348907 z. -/
def route105 : Chain :=
  ⟨⟨37217746, 150994944⟩, 24, [], 24⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37217746 150994944 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 32431 (mod 131072): B = 37360594 (mod 150994944), clock 24, endpoint 1183448 + 4782969 z. -/
def route106 : Chain :=
  ⟨⟨37360594, 150994944⟩, 24, [], 24⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37360594 150994944 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 32575 (mod 131072): B = 37526482 (mod 150994944), clock 24, endpoint 10698320 + 43046721 z. -/
def route107 : Chain :=
  ⟨⟨37526482, 150994944⟩, 24, [], 24⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 37526482 150994944 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 33826 (mod 131072): B = 38967634 (mod 150994944), clock 24, endpoint 3703058 + 14348907 z. -/
def route108 : Chain :=
  ⟨⟨38967634, 150994944⟩, 24, [], 24⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 38967634 150994944 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 34127 (mod 131072): B = 39314386 (mod 150994944), clock 24, endpoint 3736010 + 14348907 z. -/
def route109 : Chain :=
  ⟨⟨39314386, 150994944⟩, 24, [], 24⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39314386 150994944 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 34558 (mod 131072): B = 39810898 (mod 150994944), clock 24, endpoint 11349578 + 43046721 z. -/
def route110 : Chain :=
  ⟨⟨39810898, 150994944⟩, 24, [], 24⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39810898 150994944 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 34579 (mod 131072): B = 39835090 (mod 150994944), clock 24, endpoint 3785492 + 14348907 z. -/
def route111 : Chain :=
  ⟨⟨39835090, 150994944⟩, 24, [], 24⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39835090 150994944 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 34630 (mod 131072): B = 39893842 (mod 150994944), clock 24, endpoint 1263692 + 4782969 z. -/
def route112 : Chain :=
  ⟨⟨39893842, 150994944⟩, 24, [], 24⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 39893842 150994944 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 35711 (mod 131072): B = 41139154 (mod 150994944), clock 24, endpoint 1303139 + 4782969 z. -/
def route113 : Chain :=
  ⟨⟨41139154, 150994944⟩, 24, [], 24⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41139154 150994944 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 35798 (mod 131072): B = 41239378 (mod 150994944), clock 24, endpoint 11756819 + 43046721 z. -/
def route114 : Chain :=
  ⟨⟨41239378, 150994944⟩, 24, [], 24⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41239378 150994944 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 35807 (mod 131072): B = 41249746 (mod 150994944), clock 24, endpoint 3919925 + 14348907 z. -/
def route115 : Chain :=
  ⟨⟨41249746, 150994944⟩, 24, [], 24⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41249746 150994944 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 36143 (mod 131072): B = 41636818 (mod 150994944), clock 24, endpoint 35610374 + 129140163 z. -/
def route116 : Chain :=
  ⟨⟨41636818, 150994944⟩, 24, [], 24⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41636818 150994944 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 36187 (mod 131072): B = 41687506 (mod 150994944), clock 24, endpoint 1320509 + 4782969 z. -/
def route117 : Chain :=
  ⟨⟨41687506, 150994944⟩, 24, [], 24⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41687506 150994944 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 36207 (mod 131072): B = 41710546 (mod 150994944), clock 24, endpoint 11891144 + 43046721 z. -/
def route118 : Chain :=
  ⟨⟨41710546, 150994944⟩, 24, [], 24⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41710546 150994944 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 36261 (mod 131072): B = 41772754 (mod 150994944), clock 24, endpoint 1323209 + 4782969 z. -/
def route119 : Chain :=
  ⟨⟨41772754, 150994944⟩, 24, [], 24⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41772754 150994944 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 36335 (mod 131072): B = 41858002 (mod 150994944), clock 24, endpoint 11933183 + 43046721 z. -/
def route120 : Chain :=
  ⟨⟨41858002, 150994944⟩, 24, [], 24⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 41858002 150994944 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 36510 (mod 131072): B = 42059602 (mod 150994944), clock 24, endpoint 11990654 + 43046721 z. -/
def route121 : Chain :=
  ⟨⟨42059602, 150994944⟩, 24, [], 24⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42059602 150994944 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 37215 (mod 131072): B = 42871762 (mod 150994944), clock 24, endpoint 12222191 + 43046721 z. -/
def route122 : Chain :=
  ⟨⟨42871762, 150994944⟩, 24, [], 24⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 42871762 150994944 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 37511 (mod 131072): B = 43212754 (mod 150994944), clock 24, endpoint 4106468 + 14348907 z. -/
def route123 : Chain :=
  ⟨⟨43212754, 150994944⟩, 24, [], 24⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43212754 150994944 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 37944 (mod 131072): B = 43711570 (mod 150994944), clock 24, endpoint 12461609 + 43046721 z. -/
def route124 : Chain :=
  ⟨⟨43711570, 150994944⟩, 24, [], 24⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 43711570 150994944 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 38354 (mod 131072): B = 44183890 (mod 150994944), clock 24, endpoint 4198754 + 14348907 z. -/
def route125 : Chain :=
  ⟨⟨44183890, 150994944⟩, 24, [], 24⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44183890 150994944 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 38510 (mod 131072): B = 44363602 (mod 150994944), clock 24, endpoint 12647495 + 43046721 z. -/
def route126 : Chain :=
  ⟨⟨44363602, 150994944⟩, 24, [], 24⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44363602 150994944 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 38567 (mod 131072): B = 44429266 (mod 150994944), clock 24, endpoint 12666215 + 43046721 z. -/
def route127 : Chain :=
  ⟨⟨44429266, 150994944⟩, 24, [], 24⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44429266 150994944 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 38726 (mod 131072): B = 44612434 (mod 150994944), clock 24, endpoint 4239479 + 14348907 z. -/
def route128 : Chain :=
  ⟨⟨44612434, 150994944⟩, 24, [], 24⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44612434 150994944 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 38863 (mod 131072): B = 44770258 (mod 150994944), clock 24, endpoint 1418159 + 4782969 z. -/
def route129 : Chain :=
  ⟨⟨44770258, 150994944⟩, 24, [], 24⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44770258 150994944 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 38867 (mod 131072): B = 44774866 (mod 150994944), clock 24, endpoint 4254914 + 14348907 z. -/
def route130 : Chain :=
  ⟨⟨44774866, 150994944⟩, 24, [], 24⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44774866 150994944 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 39032 (mod 131072): B = 44964946 (mod 150994944), clock 24, endpoint 4272977 + 14348907 z. -/
def route131 : Chain :=
  ⟨⟨44964946, 150994944⟩, 24, [], 24⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 44964946 150994944 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 39807 (mod 131072): B = 45857746 (mod 150994944), clock 24, endpoint 4357820 + 14348907 z. -/
def route132 : Chain :=
  ⟨⟨45857746, 150994944⟩, 24, [], 24⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 45857746 150994944 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 40165 (mod 131072): B = 46270162 (mod 150994944), clock 24, endpoint 13191032 + 43046721 z. -/
def route133 : Chain :=
  ⟨⟨46270162, 150994944⟩, 24, [], 24⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46270162 150994944 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 40174 (mod 131072): B = 46280530 (mod 150994944), clock 24, endpoint 4397996 + 14348907 z. -/
def route134 : Chain :=
  ⟨⟨46280530, 150994944⟩, 24, [], 24⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46280530 150994944 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 40555 (mod 131072): B = 46719442 (mod 150994944), clock 24, endpoint 493301 + 1594323 z. -/
def route135 : Chain :=
  ⟨⟨46719442, 150994944⟩, 24, [], 24⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46719442 150994944 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 40687 (mod 131072): B = 46871506 (mod 150994944), clock 24, endpoint 4454156 + 14348907 z. -/
def route136 : Chain :=
  ⟨⟨46871506, 150994944⟩, 24, [], 24⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46871506 150994944 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 40787 (mod 131072): B = 46986706 (mod 150994944), clock 24, endpoint 1488368 + 4782969 z. -/
def route137 : Chain :=
  ⟨⟨46986706, 150994944⟩, 24, [], 24⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 46986706 150994944 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 41009 (mod 131072): B = 47242450 (mod 150994944), clock 24, endpoint 4489406 + 14348907 z. -/
def route138 : Chain :=
  ⟨⟨47242450, 150994944⟩, 24, [], 24⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47242450 150994944 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 41258 (mod 131072): B = 47529298 (mod 150994944), clock 24, endpoint 13549994 + 43046721 z. -/
def route139 : Chain :=
  ⟨⟨47529298, 150994944⟩, 24, [], 24⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47529298 150994944 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 41390 (mod 131072): B = 47681362 (mod 150994944), clock 24, endpoint 40780037 + 129140163 z. -/
def route140 : Chain :=
  ⟨⟨47681362, 150994944⟩, 24, [], 24⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47681362 150994944 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 41577 (mod 131072): B = 47896786 (mod 150994944), clock 24, endpoint 4551587 + 14348907 z. -/
def route141 : Chain :=
  ⟨⟨47896786, 150994944⟩, 24, [], 24⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 47896786 150994944 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 41703 (mod 131072): B = 48041938 (mod 150994944), clock 24, endpoint 1521794 + 4782969 z. -/
def route142 : Chain :=
  ⟨⟨48041938, 150994944⟩, 24, [], 24⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48041938 150994944 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 42303 (mod 131072): B = 48733138 (mod 150994944), clock 24, endpoint 13893194 + 43046721 z. -/
def route143 : Chain :=
  ⟨⟨48733138, 150994944⟩, 24, [], 24⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48733138 150994944 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 42419 (mod 131072): B = 48866770 (mod 150994944), clock 24, endpoint 13931291 + 43046721 z. -/
def route144 : Chain :=
  ⟨⟨48866770, 150994944⟩, 24, [], 24⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 48866770 150994944 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 43205 (mod 131072): B = 49772242 (mod 150994944), clock 24, endpoint 1576604 + 4782969 z. -/
def route145 : Chain :=
  ⟨⟨49772242, 150994944⟩, 24, [], 24⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49772242 150994944 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 43390 (mod 131072): B = 49985362 (mod 150994944), clock 24, endpoint 14250188 + 43046721 z. -/
def route146 : Chain :=
  ⟨⟨49985362, 150994944⟩, 24, [], 24⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 49985362 150994944 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 43558 (mod 131072): B = 50178898 (mod 150994944), clock 24, endpoint 4768454 + 14348907 z. -/
def route147 : Chain :=
  ⟨⟨50178898, 150994944⟩, 24, [], 24⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50178898 150994944 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 43847 (mod 131072): B = 50511826 (mod 150994944), clock 24, endpoint 1600031 + 4782969 z. -/
def route148 : Chain :=
  ⟨⟨50511826, 150994944⟩, 24, [], 24⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 50511826 150994944 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 45311 (mod 131072): B = 52198354 (mod 150994944), clock 24, endpoint 4960361 + 14348907 z. -/
def route149 : Chain :=
  ⟨⟨52198354, 150994944⟩, 24, [], 24⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52198354 150994944 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 45539 (mod 131072): B = 52461010 (mod 150994944), clock 24, endpoint 553925 + 1594323 z. -/
def route150 : Chain :=
  ⟨⟨52461010, 150994944⟩, 24, [], 24⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52461010 150994944 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 45551 (mod 131072): B = 52474834 (mod 150994944), clock 24, endpoint 1662212 + 4782969 z. -/
def route151 : Chain :=
  ⟨⟨52474834, 150994944⟩, 24, [], 24⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52474834 150994944 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 45881 (mod 131072): B = 52854994 (mod 150994944), clock 24, endpoint 1674254 + 4782969 z. -/
def route152 : Chain :=
  ⟨⟨52854994, 150994944⟩, 24, [], 24⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 52854994 150994944 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 46215 (mod 131072): B = 53239762 (mod 150994944), clock 24, endpoint 5059325 + 14348907 z. -/
def route153 : Chain :=
  ⟨⟨53239762, 150994944⟩, 24, [], 24⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53239762 150994944 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 46538 (mod 131072): B = 53611858 (mod 150994944), clock 24, endpoint 15284054 + 43046721 z. -/
def route154 : Chain :=
  ⟨⟨53611858, 150994944⟩, 24, [], 24⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53611858 150994944 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 46734 (mod 131072): B = 53837650 (mod 150994944), clock 24, endpoint 5116142 + 14348907 z. -/
def route155 : Chain :=
  ⟨⟨53837650, 150994944⟩, 24, [], 24⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 53837650 150994944 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 47345 (mod 131072): B = 54541522 (mod 150994944), clock 24, endpoint 5183030 + 14348907 z. -/
def route156 : Chain :=
  ⟨⟨54541522, 150994944⟩, 24, [], 24⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54541522 150994944 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 47412 (mod 131072): B = 54618706 (mod 150994944), clock 24, endpoint 5190365 + 14348907 z. -/
def route157 : Chain :=
  ⟨⟨54618706, 150994944⟩, 24, [], 24⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54618706 150994944 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 47510 (mod 131072): B = 54731602 (mod 150994944), clock 24, endpoint 5201093 + 14348907 z. -/
def route158 : Chain :=
  ⟨⟨54731602, 150994944⟩, 24, [], 24⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 54731602 150994944 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 47943 (mod 131072): B = 55230418 (mod 150994944), clock 24, endpoint 5248496 + 14348907 z. -/
def route159 : Chain :=
  ⟨⟨55230418, 150994944⟩, 24, [], 24⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55230418 150994944 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 48295 (mod 131072): B = 55635922 (mod 150994944), clock 24, endpoint 15861089 + 43046721 z. -/
def route160 : Chain :=
  ⟨⟨55635922, 150994944⟩, 24, [], 24⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 55635922 150994944 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 48980 (mod 131072): B = 56425042 (mod 150994944), clock 24, endpoint 5362019 + 14348907 z. -/
def route161 : Chain :=
  ⟨⟨56425042, 150994944⟩, 24, [], 24⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 56425042 150994944 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 49592 (mod 131072): B = 57130066 (mod 150994944), clock 24, endpoint 16287050 + 43046721 z. -/
def route162 : Chain :=
  ⟨⟨57130066, 150994944⟩, 24, [], 24⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57130066 150994944 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 49647 (mod 131072): B = 57193426 (mod 150994944), clock 24, endpoint 5435039 + 14348907 z. -/
def route163 : Chain :=
  ⟨⟨57193426, 150994944⟩, 24, [], 24⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57193426 150994944 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 49966 (mod 131072): B = 57560914 (mod 150994944), clock 24, endpoint 16409879 + 43046721 z. -/
def route164 : Chain :=
  ⟨⟨57560914, 150994944⟩, 24, [], 24⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57560914 150994944 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 50215 (mod 131072): B = 57847762 (mod 150994944), clock 24, endpoint 16491656 + 43046721 z. -/
def route165 : Chain :=
  ⟨⟨57847762, 150994944⟩, 24, [], 24⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 57847762 150994944 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 50405 (mod 131072): B = 58066642 (mod 150994944), clock 24, endpoint 5518019 + 14348907 z. -/
def route166 : Chain :=
  ⟨⟨58066642, 150994944⟩, 24, [], 24⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58066642 150994944 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 50793 (mod 131072): B = 58513618 (mod 150994944), clock 24, endpoint 16681484 + 43046721 z. -/
def route167 : Chain :=
  ⟨⟨58513618, 150994944⟩, 24, [], 24⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58513618 150994944 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 50839 (mod 131072): B = 58566610 (mod 150994944), clock 24, endpoint 50089772 + 129140163 z. -/
def route168 : Chain :=
  ⟨⟨58566610, 150994944⟩, 24, [], 24⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58566610 150994944 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 50952 (mod 131072): B = 58696786 (mod 150994944), clock 24, endpoint 16733702 + 43046721 z. -/
def route169 : Chain :=
  ⟨⟨58696786, 150994944⟩, 24, [], 24⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 58696786 150994944 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 51230 (mod 131072): B = 59017042 (mod 150994944), clock 24, endpoint 50475008 + 129140163 z. -/
def route170 : Chain :=
  ⟨⟨59017042, 150994944⟩, 24, [], 24⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59017042 150994944 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 51341 (mod 131072): B = 59144914 (mod 150994944), clock 24, endpoint 1873496 + 4782969 z. -/
def route171 : Chain :=
  ⟨⟨59144914, 150994944⟩, 24, [], 24⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59144914 150994944 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 51653 (mod 131072): B = 59504338 (mod 150994944), clock 24, endpoint 1884881 + 4782969 z. -/
def route172 : Chain :=
  ⟨⟨59504338, 150994944⟩, 24, [], 24⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59504338 150994944 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 51767 (mod 131072): B = 59635666 (mod 150994944), clock 24, endpoint 5667122 + 14348907 z. -/
def route173 : Chain :=
  ⟨⟨59635666, 150994944⟩, 24, [], 24⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59635666 150994944 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 52038 (mod 131072): B = 59947858 (mod 150994944), clock 24, endpoint 1898930 + 4782969 z. -/
def route174 : Chain :=
  ⟨⟨59947858, 150994944⟩, 24, [], 24⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 59947858 150994944 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 52606 (mod 131072): B = 60602194 (mod 150994944), clock 24, endpoint 1919657 + 4782969 z. -/
def route175 : Chain :=
  ⟨⟨60602194, 150994944⟩, 24, [], 24⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60602194 150994944 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 52775 (mod 131072): B = 60796882 (mod 150994944), clock 24, endpoint 5777471 + 14348907 z. -/
def route176 : Chain :=
  ⟨⟨60796882, 150994944⟩, 24, [], 24⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 60796882 150994944 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 53043 (mod 131072): B = 61105618 (mod 150994944), clock 24, endpoint 17420429 + 43046721 z. -/
def route177 : Chain :=
  ⟨⟨61105618, 150994944⟩, 24, [], 24⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61105618 150994944 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 53102 (mod 131072): B = 61173586 (mod 150994944), clock 24, endpoint 17439806 + 43046721 z. -/
def route178 : Chain :=
  ⟨⟨61173586, 150994944⟩, 24, [], 24⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61173586 150994944 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 53807 (mod 131072): B = 61985746 (mod 150994944), clock 24, endpoint 5890448 + 14348907 z. -/
def route179 : Chain :=
  ⟨⟨61985746, 150994944⟩, 24, [], 24⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 61985746 150994944 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 53911 (mod 131072): B = 62105554 (mod 150994944), clock 24, endpoint 5901833 + 14348907 z. -/
def route180 : Chain :=
  ⟨⟨62105554, 150994944⟩, 24, [], 24⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62105554 150994944 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 54119 (mod 131072): B = 62345170 (mod 150994944), clock 24, endpoint 53321429 + 129140163 z. -/
def route181 : Chain :=
  ⟨⟨62345170, 150994944⟩, 24, [], 24⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62345170 150994944 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 54131 (mod 131072): B = 62358994 (mod 150994944), clock 24, endpoint 5925917 + 14348907 z. -/
def route182 : Chain :=
  ⟨⟨62358994, 150994944⟩, 24, [], 24⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 62358994 150994944 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 55026 (mod 131072): B = 63390034 (mod 150994944), clock 24, endpoint 18071687 + 43046721 z. -/
def route183 : Chain :=
  ⟨⟨63390034, 150994944⟩, 24, [], 24⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63390034 150994944 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 55151 (mod 131072): B = 63534034 (mod 150994944), clock 24, endpoint 6037580 + 14348907 z. -/
def route184 : Chain :=
  ⟨⟨63534034, 150994944⟩, 24, [], 24⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63534034 150994944 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 55475 (mod 131072): B = 63907282 (mod 150994944), clock 24, endpoint 54657443 + 129140163 z. -/
def route185 : Chain :=
  ⟨⟨63907282, 150994944⟩, 24, [], 24⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 63907282 150994944 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 55709 (mod 131072): B = 64176850 (mod 150994944), clock 24, endpoint 677630 + 1594323 z. -/
def route186 : Chain :=
  ⟨⟨64176850, 150994944⟩, 24, [], 24⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64176850 150994944 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 55749 (mod 131072): B = 64222930 (mod 150994944), clock 24, endpoint 6103046 + 14348907 z. -/
def route187 : Chain :=
  ⟨⟨64222930, 150994944⟩, 24, [], 24⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64222930 150994944 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 55887 (mod 131072): B = 64381906 (mod 150994944), clock 24, endpoint 18354458 + 43046721 z. -/
def route188 : Chain :=
  ⟨⟨64381906, 150994944⟩, 24, [], 24⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64381906 150994944 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 55941 (mod 131072): B = 64444114 (mod 150994944), clock 24, endpoint 2041355 + 4782969 z. -/
def route189 : Chain :=
  ⟨⟨64444114, 150994944⟩, 24, [], 24⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64444114 150994944 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 56005 (mod 131072): B = 64517842 (mod 150994944), clock 24, endpoint 6131072 + 14348907 z. -/
def route190 : Chain :=
  ⟨⟨64517842, 150994944⟩, 24, [], 24⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 64517842 150994944 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 56574 (mod 131072): B = 65173330 (mod 150994944), clock 24, endpoint 6193361 + 14348907 z. -/
def route191 : Chain :=
  ⟨⟨65173330, 150994944⟩, 24, [], 24⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65173330 150994944 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 56955 (mod 131072): B = 65612242 (mod 150994944), clock 24, endpoint 692786 + 1594323 z. -/
def route192 : Chain :=
  ⟨⟨65612242, 150994944⟩, 24, [], 24⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65612242 150994944 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 56978 (mod 131072): B = 65638738 (mod 150994944), clock 24, endpoint 18712763 + 43046721 z. -/
def route193 : Chain :=
  ⟨⟨65638738, 150994944⟩, 24, [], 24⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65638738 150994944 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 57087 (mod 131072): B = 65764306 (mod 150994944), clock 24, endpoint 6249521 + 14348907 z. -/
def route194 : Chain :=
  ⟨⟨65764306, 150994944⟩, 24, [], 24⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65764306 150994944 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 57191 (mod 131072): B = 65884114 (mod 150994944), clock 24, endpoint 6260906 + 14348907 z. -/
def route195 : Chain :=
  ⟨⟨65884114, 150994944⟩, 24, [], 24⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 65884114 150994944 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 57462 (mod 131072): B = 66196306 (mod 150994944), clock 24, endpoint 2096858 + 4782969 z. -/
def route196 : Chain :=
  ⟨⟨66196306, 150994944⟩, 24, [], 24⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66196306 150994944 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 57591 (mod 131072): B = 66344914 (mod 150994944), clock 24, endpoint 18914087 + 43046721 z. -/
def route197 : Chain :=
  ⟨⟨66344914, 150994944⟩, 24, [], 24⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66344914 150994944 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 57669 (mod 131072): B = 66434770 (mod 150994944), clock 24, endpoint 701471 + 1594323 z. -/
def route198 : Chain :=
  ⟨⟨66434770, 150994944⟩, 24, [], 24⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66434770 150994944 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 57765 (mod 131072): B = 66545362 (mod 150994944), clock 24, endpoint 6323744 + 14348907 z. -/
def route199 : Chain :=
  ⟨⟨66545362, 150994944⟩, 24, [], 24⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66545362 150994944 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 57875 (mod 131072): B = 66672082 (mod 150994944), clock 24, endpoint 6335786 + 14348907 z. -/
def route200 : Chain :=
  ⟨⟨66672082, 150994944⟩, 24, [], 24⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66672082 150994944 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 58029 (mod 131072): B = 66849490 (mod 150994944), clock 24, endpoint 2117549 + 4782969 z. -/
def route201 : Chain :=
  ⟨⟨66849490, 150994944⟩, 24, [], 24⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 66849490 150994944 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 58663 (mod 131072): B = 67579858 (mod 150994944), clock 24, endpoint 6422051 + 14348907 z. -/
def route202 : Chain :=
  ⟨⟨67579858, 150994944⟩, 24, [], 24⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67579858 150994944 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 58712 (mod 131072): B = 67636306 (mod 150994944), clock 24, endpoint 6427415 + 14348907 z. -/
def route203 : Chain :=
  ⟨⟨67636306, 150994944⟩, 24, [], 24⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 67636306 150994944 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 59090 (mod 131072): B = 68071762 (mod 150994944), clock 24, endpoint 19406387 + 43046721 z. -/
def route204 : Chain :=
  ⟨⟨68071762, 150994944⟩, 24, [], 24⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68071762 150994944 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 59121 (mod 131072): B = 68107474 (mod 150994944), clock 24, endpoint 6472190 + 14348907 z. -/
def route205 : Chain :=
  ⟨⟨68107474, 150994944⟩, 24, [], 24⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68107474 150994944 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 59331 (mod 131072): B = 68349394 (mod 150994944), clock 24, endpoint 2165060 + 4782969 z. -/
def route206 : Chain :=
  ⟨⟨68349394, 150994944⟩, 24, [], 24⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68349394 150994944 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 59831 (mod 131072): B = 68925394 (mod 150994944), clock 24, endpoint 19649747 + 43046721 z. -/
def route207 : Chain :=
  ⟨⟨68925394, 150994944⟩, 24, [], 24⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 68925394 150994944 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 59943 (mod 131072): B = 69054418 (mod 150994944), clock 24, endpoint 19686530 + 43046721 z. -/
def route208 : Chain :=
  ⟨⟨69054418, 150994944⟩, 24, [], 24⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69054418 150994944 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 60176 (mod 131072): B = 69322834 (mod 150994944), clock 24, endpoint 6587684 + 14348907 z. -/
def route209 : Chain :=
  ⟨⟨69322834, 150994944⟩, 24, [], 24⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69322834 150994944 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 60367 (mod 131072): B = 69542866 (mod 150994944), clock 24, endpoint 6608594 + 14348907 z. -/
def route210 : Chain :=
  ⟨⟨69542866, 150994944⟩, 24, [], 24⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 69542866 150994944 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 61033 (mod 131072): B = 70310098 (mod 150994944), clock 24, endpoint 6681503 + 14348907 z. -/
def route211 : Chain :=
  ⟨⟨70310098, 150994944⟩, 24, [], 24⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70310098 150994944 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 61255 (mod 131072): B = 70565842 (mod 150994944), clock 24, endpoint 2235269 + 4782969 z. -/
def route212 : Chain :=
  ⟨⟨70565842, 150994944⟩, 24, [], 24⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 70565842 150994944 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 61943 (mod 131072): B = 71358418 (mod 150994944), clock 24, endpoint 6781124 + 14348907 z. -/
def route213 : Chain :=
  ⟨⟨71358418, 150994944⟩, 24, [], 24⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71358418 150994944 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 62099 (mod 131072): B = 71538130 (mod 150994944), clock 24, endpoint 20394605 + 43046721 z. -/
def route214 : Chain :=
  ⟨⟨71538130, 150994944⟩, 24, [], 24⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71538130 150994944 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 62264 (mod 131072): B = 71728210 (mod 150994944), clock 24, endpoint 20448794 + 43046721 z. -/
def route215 : Chain :=
  ⟨⟨71728210, 150994944⟩, 24, [], 24⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 71728210 150994944 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 62615 (mod 131072): B = 72132562 (mod 150994944), clock 24, endpoint 6854690 + 14348907 z. -/
def route216 : Chain :=
  ⟨⟨72132562, 150994944⟩, 24, [], 24⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72132562 150994944 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 62639 (mod 131072): B = 72160210 (mod 150994944), clock 24, endpoint 6857318 + 14348907 z. -/
def route217 : Chain :=
  ⟨⟨72160210, 150994944⟩, 24, [], 24⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72160210 150994944 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 62664 (mod 131072): B = 72189010 (mod 150994944), clock 24, endpoint 6860054 + 14348907 z. -/
def route218 : Chain :=
  ⟨⟨72189010, 150994944⟩, 24, [], 24⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72189010 150994944 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 62723 (mod 131072): B = 72256978 (mod 150994944), clock 24, endpoint 6866513 + 14348907 z. -/
def route219 : Chain :=
  ⟨⟨72256978, 150994944⟩, 24, [], 24⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72256978 150994944 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 62739 (mod 131072): B = 72275410 (mod 150994944), clock 24, endpoint 2289422 + 4782969 z. -/
def route220 : Chain :=
  ⟨⟨72275410, 150994944⟩, 24, [], 24⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72275410 150994944 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 62887 (mod 131072): B = 72445906 (mod 150994944), clock 24, endpoint 20653400 + 43046721 z. -/
def route221 : Chain :=
  ⟨⟨72445906, 150994944⟩, 24, [], 24⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 72445906 150994944 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 63447 (mod 131072): B = 73091026 (mod 150994944), clock 24, endpoint 20837315 + 43046721 z. -/
def route222 : Chain :=
  ⟨⟨73091026, 150994944⟩, 24, [], 24⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73091026 150994944 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 63582 (mod 131072): B = 73246546 (mod 150994944), clock 24, endpoint 2320184 + 4782969 z. -/
def route223 : Chain :=
  ⟨⟨73246546, 150994944⟩, 24, [], 24⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73246546 150994944 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 63966 (mod 131072): B = 73688914 (mod 150994944), clock 24, endpoint 2334197 + 4782969 z. -/
def route224 : Chain :=
  ⟨⟨73688914, 150994944⟩, 24, [], 24⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 73688914 150994944 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 64435 (mod 131072): B = 74229202 (mod 150994944), clock 24, endpoint 7053932 + 14348907 z. -/
def route225 : Chain :=
  ⟨⟨74229202, 150994944⟩, 24, [], 24⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 74229202 150994944 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 65272 (mod 131072): B = 75193426 (mod 150994944), clock 24, endpoint 7145561 + 14348907 z. -/
def route226 : Chain :=
  ⟨⟨75193426, 150994944⟩, 24, [], 24⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75193426 150994944 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 65779 (mod 131072): B = 75777490 (mod 150994944), clock 24, endpoint 7201064 + 14348907 z. -/
def route227 : Chain :=
  ⟨⟨75777490, 150994944⟩, 24, [], 24⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75777490 150994944 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 65891 (mod 131072): B = 75906514 (mod 150994944), clock 24, endpoint 2404442 + 4782969 z. -/
def route228 : Chain :=
  ⟨⟨75906514, 150994944⟩, 24, [], 24⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75906514 150994944 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 65895 (mod 131072): B = 75911122 (mod 150994944), clock 24, endpoint 7213763 + 14348907 z. -/
def route229 : Chain :=
  ⟨⟨75911122, 150994944⟩, 24, [], 24⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75911122 150994944 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 65950 (mod 131072): B = 75974482 (mod 150994944), clock 24, endpoint 7219784 + 14348907 z. -/
def route230 : Chain :=
  ⟨⟨75974482, 150994944⟩, 24, [], 24⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 75974482 150994944 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 66163 (mod 131072): B = 76219858 (mod 150994944), clock 24, endpoint 21729305 + 43046721 z. -/
def route231 : Chain :=
  ⟨⟨76219858, 150994944⟩, 24, [], 24⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76219858 150994944 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 66391 (mod 131072): B = 76482514 (mod 150994944), clock 24, endpoint 21804185 + 43046721 z. -/
def route232 : Chain :=
  ⟨⟨76482514, 150994944⟩, 24, [], 24⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76482514 150994944 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 66451 (mod 131072): B = 76551634 (mod 150994944), clock 24, endpoint 65471672 + 129140163 z. -/
def route233 : Chain :=
  ⟨⟨76551634, 150994944⟩, 24, [], 24⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76551634 150994944 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 66515 (mod 131072): B = 76625362 (mod 150994944), clock 24, endpoint 21844910 + 43046721 z. -/
def route234 : Chain :=
  ⟨⟨76625362, 150994944⟩, 24, [], 24⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76625362 150994944 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 66643 (mod 131072): B = 76772818 (mod 150994944), clock 24, endpoint 21886949 + 43046721 z. -/
def route235 : Chain :=
  ⟨⟨76772818, 150994944⟩, 24, [], 24⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76772818 150994944 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 66807 (mod 131072): B = 76961746 (mod 150994944), clock 24, endpoint 2437868 + 4782969 z. -/
def route236 : Chain :=
  ⟨⟨76961746, 150994944⟩, 24, [], 24⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 76961746 150994944 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 66927 (mod 131072): B = 77099986 (mod 150994944), clock 24, endpoint 7326740 + 14348907 z. -/
def route237 : Chain :=
  ⟨⟨77099986, 150994944⟩, 24, [], 24⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77099986 150994944 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 67416 (mod 131072): B = 77663314 (mod 150994944), clock 24, endpoint 7380272 + 14348907 z. -/
def route238 : Chain :=
  ⟨⟨77663314, 150994944⟩, 24, [], 24⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77663314 150994944 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 67639 (mod 131072): B = 77920210 (mod 150994944), clock 24, endpoint 22214054 + 43046721 z. -/
def route239 : Chain :=
  ⟨⟨77920210, 150994944⟩, 24, [], 24⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 77920210 150994944 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 68503 (mod 131072): B = 78915538 (mod 150994944), clock 24, endpoint 7499270 + 14348907 z. -/
def route240 : Chain :=
  ⟨⟨78915538, 150994944⟩, 24, [], 24⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 78915538 150994944 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 68660 (mod 131072): B = 79096402 (mod 150994944), clock 24, endpoint 7516457 + 14348907 z. -/
def route241 : Chain :=
  ⟨⟨79096402, 150994944⟩, 24, [], 24⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79096402 150994944 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 68662 (mod 131072): B = 79098706 (mod 150994944), clock 24, endpoint 7516676 + 14348907 z. -/
def route242 : Chain :=
  ⟨⟨79098706, 150994944⟩, 24, [], 24⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79098706 150994944 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 68818 (mod 131072): B = 79278418 (mod 150994944), clock 24, endpoint 22601261 + 43046721 z. -/
def route243 : Chain :=
  ⟨⟨79278418, 150994944⟩, 24, [], 24⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79278418 150994944 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 68953 (mod 131072): B = 79433938 (mod 150994944), clock 24, endpoint 7548533 + 14348907 z. -/
def route244 : Chain :=
  ⟨⟨79433938, 150994944⟩, 24, [], 24⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 79433938 150994944 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 69783 (mod 131072): B = 80390098 (mod 150994944), clock 24, endpoint 22918187 + 43046721 z. -/
def route245 : Chain :=
  ⟨⟨80390098, 150994944⟩, 24, [], 24⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80390098 150994944 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 69957 (mod 131072): B = 80590546 (mod 150994944), clock 24, endpoint 2552816 + 4782969 z. -/
def route246 : Chain :=
  ⟨⟨80590546, 150994944⟩, 24, [], 24⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 80590546 150994944 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 70482 (mod 131072): B = 81195346 (mod 150994944), clock 24, endpoint 7715918 + 14348907 z. -/
def route247 : Chain :=
  ⟨⟨81195346, 150994944⟩, 24, [], 24⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81195346 150994944 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 70641 (mod 131072): B = 81378514 (mod 150994944), clock 24, endpoint 7733324 + 14348907 z. -/
def route248 : Chain :=
  ⟨⟨81378514, 150994944⟩, 24, [], 24⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81378514 150994944 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 70995 (mod 131072): B = 81786322 (mod 150994944), clock 24, endpoint 7772078 + 14348907 z. -/
def route249 : Chain :=
  ⟨⟨81786322, 150994944⟩, 24, [], 24⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 81786322 150994944 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 71206 (mod 131072): B = 82029394 (mod 150994944), clock 24, endpoint 23385530 + 43046721 z. -/
def route250 : Chain :=
  ⟨⟨82029394, 150994944⟩, 24, [], 24⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82029394 150994944 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 71698 (mod 131072): B = 82596178 (mod 150994944), clock 24, endpoint 70641335 + 129140163 z. -/
def route251 : Chain :=
  ⟨⟨82596178, 150994944⟩, 24, [], 24⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82596178 150994944 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 71783 (mod 131072): B = 82694098 (mod 150994944), clock 24, endpoint 7858343 + 14348907 z. -/
def route252 : Chain :=
  ⟨⟨82694098, 150994944⟩, 24, [], 24⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 82694098 150994944 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 72109 (mod 131072): B = 83069650 (mod 150994944), clock 24, endpoint 877115 + 1594323 z. -/
def route253 : Chain :=
  ⟨⟨83069650, 150994944⟩, 24, [], 24⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83069650 150994944 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 72432 (mod 131072): B = 83441746 (mod 150994944), clock 24, endpoint 2643131 + 4782969 z. -/
def route254 : Chain :=
  ⟨⟨83441746, 150994944⟩, 24, [], 24⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83441746 150994944 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 72455 (mod 131072): B = 83468242 (mod 150994944), clock 24, endpoint 7931909 + 14348907 z. -/
def route255 : Chain :=
  ⟨⟨83468242, 150994944⟩, 24, [], 24⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83468242 150994944 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 72616 (mod 131072): B = 83653714 (mod 150994944), clock 24, endpoint 2649845 + 4782969 z. -/
def route256 : Chain :=
  ⟨⟨83653714, 150994944⟩, 24, [], 24⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83653714 150994944 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 72663 (mod 131072): B = 83707858 (mod 150994944), clock 24, endpoint 71592113 + 129140163 z. -/
def route257 : Chain :=
  ⟨⟨83707858, 150994944⟩, 24, [], 24⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83707858 150994944 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 72727 (mod 131072): B = 83781586 (mod 150994944), clock 24, endpoint 23885057 + 43046721 z. -/
def route258 : Chain :=
  ⟨⟨83781586, 150994944⟩, 24, [], 24⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 83781586 150994944 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 73063 (mod 131072): B = 84168658 (mod 150994944), clock 24, endpoint 23995406 + 43046721 z. -/
def route259 : Chain :=
  ⟨⟨84168658, 150994944⟩, 24, [], 24⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84168658 150994944 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 73701 (mod 131072): B = 84903634 (mod 150994944), clock 24, endpoint 8068313 + 14348907 z. -/
def route260 : Chain :=
  ⟨⟨84903634, 150994944⟩, 24, [], 24⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 84903634 150994944 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 73866 (mod 131072): B = 85093714 (mod 150994944), clock 24, endpoint 8086376 + 14348907 z. -/
def route261 : Chain :=
  ⟨⟨85093714, 150994944⟩, 24, [], 24⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85093714 150994944 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 73976 (mod 131072): B = 85220434 (mod 150994944), clock 24, endpoint 8098418 + 14348907 z. -/
def route262 : Chain :=
  ⟨⟨85220434, 150994944⟩, 24, [], 24⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85220434 150994944 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 74110 (mod 131072): B = 85374802 (mod 150994944), clock 24, endpoint 8113088 + 14348907 z. -/
def route263 : Chain :=
  ⟨⟨85374802, 150994944⟩, 24, [], 24⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 85374802 150994944 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 75384 (mod 131072): B = 86842450 (mod 150994944), clock 24, endpoint 24757670 + 43046721 z. -/
def route264 : Chain :=
  ⟨⟨86842450, 150994944⟩, 24, [], 24⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 86842450 150994944 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 75567 (mod 131072): B = 87053266 (mod 150994944), clock 24, endpoint 24817772 + 43046721 z. -/
def route265 : Chain :=
  ⟨⟨87053266, 150994944⟩, 24, [], 24⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87053266 150994944 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 75859 (mod 131072): B = 87389650 (mod 150994944), clock 24, endpoint 2768186 + 4782969 z. -/
def route266 : Chain :=
  ⟨⟨87389650, 150994944⟩, 24, [], 24⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87389650 150994944 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 75891 (mod 131072): B = 87426514 (mod 150994944), clock 24, endpoint 24924179 + 43046721 z. -/
def route267 : Chain :=
  ⟨⟨87426514, 150994944⟩, 24, [], 24⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87426514 150994944 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 75943 (mod 131072): B = 87486418 (mod 150994944), clock 24, endpoint 74823770 + 129140163 z. -/
def route268 : Chain :=
  ⟨⟨87486418, 150994944⟩, 24, [], 24⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87486418 150994944 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 76358 (mod 131072): B = 87964498 (mod 150994944), clock 24, endpoint 8359184 + 14348907 z. -/
def route269 : Chain :=
  ⟨⟨87964498, 150994944⟩, 24, [], 24⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 87964498 150994944 :=
  path (face J) hinv route269 (by decide +kernel)

/-- n = 76463 (mod 131072): B = 88085458 (mod 150994944), clock 24, endpoint 2790227 + 4782969 z. -/
def route270 : Chain :=
  ⟨⟨88085458, 150994944⟩, 24, [], 24⟩

theorem line270 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88085458 150994944 :=
  path (face J) hinv route270 (by decide +kernel)

/-- n = 76846 (mod 131072): B = 88526674 (mod 150994944), clock 24, endpoint 25237820 + 43046721 z. -/
def route271 : Chain :=
  ⟨⟨88526674, 150994944⟩, 24, [], 24⟩

theorem line271 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88526674 150994944 :=
  path (face J) hinv route271 (by decide +kernel)

/-- n = 77015 (mod 131072): B = 88721362 (mod 150994944), clock 24, endpoint 227639909 + 387420489 z. -/
def route272 : Chain :=
  ⟨⟨88721362, 150994944⟩, 24, [], 24⟩

theorem line272 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88721362 150994944 :=
  path (face J) hinv route272 (by decide +kernel)

/-- n = 77042 (mod 131072): B = 88752466 (mod 150994944), clock 24, endpoint 8434064 + 14348907 z. -/
def route273 : Chain :=
  ⟨⟨88752466, 150994944⟩, 24, [], 24⟩

theorem line273 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 88752466 150994944 :=
  path (face J) hinv route273 (by decide +kernel)

/-- n = 77363 (mod 131072): B = 89122258 (mod 150994944), clock 24, endpoint 25407614 + 43046721 z. -/
def route274 : Chain :=
  ⟨⟨89122258, 150994944⟩, 24, [], 24⟩

theorem line274 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89122258 150994944 :=
  path (face J) hinv route274 (by decide +kernel)

/-- n = 77445 (mod 131072): B = 89216722 (mod 150994944), clock 24, endpoint 8478182 + 14348907 z. -/
def route275 : Chain :=
  ⟨⟨89216722, 150994944⟩, 24, [], 24⟩

theorem line275 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 89216722 150994944 :=
  path (face J) hinv route275 (by decide +kernel)

/-- n = 79287 (mod 131072): B = 91338706 (mod 150994944), clock 24, endpoint 26039495 + 43046721 z. -/
def route276 : Chain :=
  ⟨⟨91338706, 150994944⟩, 24, [], 24⟩

theorem line276 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91338706 150994944 :=
  path (face J) hinv route276 (by decide +kernel)

/-- n = 79448 (mod 131072): B = 91524178 (mod 150994944), clock 24, endpoint 26092370 + 43046721 z. -/
def route277 : Chain :=
  ⟨⟨91524178, 150994944⟩, 24, [], 24⟩

theorem line277 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91524178 150994944 :=
  path (face J) hinv route277 (by decide +kernel)

/-- n = 79589 (mod 131072): B = 91686610 (mod 150994944), clock 24, endpoint 8712893 + 14348907 z. -/
def route278 : Chain :=
  ⟨⟨91686610, 150994944⟩, 24, [], 24⟩

theorem line278 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91686610 150994944 :=
  path (face J) hinv route278 (by decide +kernel)

/-- n = 79736 (mod 131072): B = 91855954 (mod 150994944), clock 24, endpoint 78560867 + 129140163 z. -/
def route279 : Chain :=
  ⟨⟨91855954, 150994944⟩, 24, [], 24⟩

theorem line279 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 91855954 150994944 :=
  path (face J) hinv route279 (by decide +kernel)

/-- n = 79955 (mod 131072): B = 92108242 (mod 150994944), clock 24, endpoint 8752961 + 14348907 z. -/
def route280 : Chain :=
  ⟨⟨92108242, 150994944⟩, 24, [], 24⟩

theorem line280 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92108242 150994944 :=
  path (face J) hinv route280 (by decide +kernel)

/-- n = 80274 (mod 131072): B = 92475730 (mod 150994944), clock 24, endpoint 26363645 + 43046721 z. -/
def route281 : Chain :=
  ⟨⟨92475730, 150994944⟩, 24, [], 24⟩

theorem line281 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92475730 150994944 :=
  path (face J) hinv route281 (by decide +kernel)

/-- n = 80310 (mod 131072): B = 92517202 (mod 150994944), clock 24, endpoint 8791823 + 14348907 z. -/
def route282 : Chain :=
  ⟨⟨92517202, 150994944⟩, 24, [], 24⟩

theorem line282 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92517202 150994944 :=
  path (face J) hinv route282 (by decide +kernel)

/-- n = 80694 (mod 131072): B = 92959570 (mod 150994944), clock 24, endpoint 26501582 + 43046721 z. -/
def route283 : Chain :=
  ⟨⟨92959570, 150994944⟩, 24, [], 24⟩

theorem line283 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 92959570 150994944 :=
  path (face J) hinv route283 (by decide +kernel)

/-- n = 80835 (mod 131072): B = 93122002 (mod 150994944), clock 24, endpoint 8849297 + 14348907 z. -/
def route284 : Chain :=
  ⟨⟨93122002, 150994944⟩, 24, [], 24⟩

theorem line284 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93122002 150994944 :=
  path (face J) hinv route284 (by decide +kernel)

/-- n = 81098 (mod 131072): B = 93424978 (mod 150994944), clock 24, endpoint 8878088 + 14348907 z. -/
def route285 : Chain :=
  ⟨⟨93424978, 150994944⟩, 24, [], 24⟩

theorem line285 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93424978 150994944 :=
  path (face J) hinv route285 (by decide +kernel)

/-- n = 81159 (mod 131072): B = 93495250 (mod 150994944), clock 24, endpoint 8884766 + 14348907 z. -/
def route286 : Chain :=
  ⟨⟨93495250, 150994944⟩, 24, [], 24⟩

theorem line286 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93495250 150994944 :=
  path (face J) hinv route286 (by decide +kernel)

/-- n = 81173 (mod 131072): B = 93511378 (mod 150994944), clock 24, endpoint 2962100 + 4782969 z. -/
def route287 : Chain :=
  ⟨⟨93511378, 150994944⟩, 24, [], 24⟩

theorem line287 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 93511378 150994944 :=
  path (face J) hinv route287 (by decide +kernel)

/-- n = 81797 (mod 131072): B = 94230226 (mod 150994944), clock 24, endpoint 26863832 + 43046721 z. -/
def route288 : Chain :=
  ⟨⟨94230226, 150994944⟩, 24, [], 24⟩

theorem line288 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94230226 150994944 :=
  path (face J) hinv route288 (by decide +kernel)

/-- n = 81833 (mod 131072): B = 94271698 (mod 150994944), clock 24, endpoint 2986184 + 4782969 z. -/
def route289 : Chain :=
  ⟨⟨94271698, 150994944⟩, 24, [], 24⟩

theorem line289 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94271698 150994944 :=
  path (face J) hinv route289 (by decide +kernel)

/-- n = 82246 (mod 131072): B = 94747474 (mod 150994944), clock 24, endpoint 9003764 + 14348907 z. -/
def route290 : Chain :=
  ⟨⟨94747474, 150994944⟩, 24, [], 24⟩

theorem line290 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94747474 150994944 :=
  path (face J) hinv route290 (by decide +kernel)

/-- n = 82289 (mod 131072): B = 94797010 (mod 150994944), clock 24, endpoint 9008471 + 14348907 z. -/
def route291 : Chain :=
  ⟨⟨94797010, 150994944⟩, 24, [], 24⟩

theorem line291 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 94797010 150994944 :=
  path (face J) hinv route291 (by decide +kernel)

/-- n = 82567 (mod 131072): B = 95117266 (mod 150994944), clock 24, endpoint 27116714 + 43046721 z. -/
def route292 : Chain :=
  ⟨⟨95117266, 150994944⟩, 24, [], 24⟩

theorem line292 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95117266 150994944 :=
  path (face J) hinv route292 (by decide +kernel)

/-- n = 82570 (mod 131072): B = 95120722 (mod 150994944), clock 24, endpoint 9039233 + 14348907 z. -/
def route293 : Chain :=
  ⟨⟨95120722, 150994944⟩, 24, [], 24⟩

theorem line293 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95120722 150994944 :=
  path (face J) hinv route293 (by decide +kernel)

/-- n = 82903 (mod 131072): B = 95504338 (mod 150994944), clock 24, endpoint 27227063 + 43046721 z. -/
def route294 : Chain :=
  ⟨⟨95504338, 150994944⟩, 24, [], 24⟩

theorem line294 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 95504338 150994944 :=
  path (face J) hinv route294 (by decide +kernel)

/-- n = 83406 (mod 131072): B = 96083794 (mod 150994944), clock 24, endpoint 27392258 + 43046721 z. -/
def route295 : Chain :=
  ⟨⟨96083794, 150994944⟩, 24, [], 24⟩

theorem line295 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96083794 150994944 :=
  path (face J) hinv route295 (by decide +kernel)

/-- n = 83410 (mod 131072): B = 96088402 (mod 150994944), clock 24, endpoint 27393572 + 43046721 z. -/
def route296 : Chain :=
  ⟨⟨96088402, 150994944⟩, 24, [], 24⟩

theorem line296 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96088402 150994944 :=
  path (face J) hinv route296 (by decide +kernel)

/-- n = 83653 (mod 131072): B = 96368338 (mod 150994944), clock 24, endpoint 1017533 + 1594323 z. -/
def route297 : Chain :=
  ⟨⟨96368338, 150994944⟩, 24, [], 24⟩

theorem line297 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96368338 150994944 :=
  path (face J) hinv route297 (by decide +kernel)

/-- n = 83814 (mod 131072): B = 96553810 (mod 150994944), clock 24, endpoint 9175418 + 14348907 z. -/
def route298 : Chain :=
  ⟨⟨96553810, 150994944⟩, 24, [], 24⟩

theorem line298 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96553810 150994944 :=
  path (face J) hinv route298 (by decide +kernel)

/-- n = 83816 (mod 131072): B = 96556114 (mod 150994944), clock 24, endpoint 9175637 + 14348907 z. -/
def route299 : Chain :=
  ⟨⟨96556114, 150994944⟩, 24, [], 24⟩

theorem line299 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96556114 150994944 :=
  path (face J) hinv route299 (by decide +kernel)

/-- n = 83926 (mod 131072): B = 96682834 (mod 150994944), clock 24, endpoint 9187679 + 14348907 z. -/
def route300 : Chain :=
  ⟨⟨96682834, 150994944⟩, 24, [], 24⟩

theorem line300 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96682834 150994944 :=
  path (face J) hinv route300 (by decide +kernel)

/-- n = 84115 (mod 131072): B = 96900562 (mod 150994944), clock 24, endpoint 9208370 + 14348907 z. -/
def route301 : Chain :=
  ⟨⟨96900562, 150994944⟩, 24, [], 24⟩

theorem line301 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 96900562 150994944 :=
  path (face J) hinv route301 (by decide +kernel)

/-- n = 84280 (mod 131072): B = 97090642 (mod 150994944), clock 24, endpoint 9226433 + 14348907 z. -/
def route302 : Chain :=
  ⟨⟨97090642, 150994944⟩, 24, [], 24⟩

theorem line302 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97090642 150994944 :=
  path (face J) hinv route302 (by decide +kernel)

/-- n = 84325 (mod 131072): B = 97142482 (mod 150994944), clock 24, endpoint 3077120 + 4782969 z. -/
def route303 : Chain :=
  ⟨⟨97142482, 150994944⟩, 24, [], 24⟩

theorem line303 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97142482 150994944 :=
  path (face J) hinv route303 (by decide +kernel)

/-- n = 84783 (mod 131072): B = 97670098 (mod 150994944), clock 24, endpoint 3093833 + 4782969 z. -/
def route304 : Chain :=
  ⟨⟨97670098, 150994944⟩, 24, [], 24⟩

theorem line304 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97670098 150994944 :=
  path (face J) hinv route304 (by decide +kernel)

/-- n = 85056 (mod 131072): B = 97984594 (mod 150994944), clock 24, endpoint 9311384 + 14348907 z. -/
def route305 : Chain :=
  ⟨⟨97984594, 150994944⟩, 24, [], 24⟩

theorem line305 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 97984594 150994944 :=
  path (face J) hinv route305 (by decide +kernel)

/-- n = 85269 (mod 131072): B = 98229970 (mod 150994944), clock 24, endpoint 9334703 + 14348907 z. -/
def route306 : Chain :=
  ⟨⟨98229970, 150994944⟩, 24, [], 24⟩

theorem line306 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98229970 150994944 :=
  path (face J) hinv route306 (by decide +kernel)

/-- n = 85459 (mod 131072): B = 98448850 (mod 150994944), clock 24, endpoint 9355502 + 14348907 z. -/
def route307 : Chain :=
  ⟨⟨98448850, 150994944⟩, 24, [], 24⟩

theorem line307 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98448850 150994944 :=
  path (face J) hinv route307 (by decide +kernel)

/-- n = 85630 (mod 131072): B = 98645842 (mod 150994944), clock 24, endpoint 9374222 + 14348907 z. -/
def route308 : Chain :=
  ⟨⟨98645842, 150994944⟩, 24, [], 24⟩

theorem line308 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98645842 150994944 :=
  path (face J) hinv route308 (by decide +kernel)

/-- n = 85847 (mod 131072): B = 98895826 (mod 150994944), clock 24, endpoint 28193933 + 43046721 z. -/
def route309 : Chain :=
  ⟨⟨98895826, 150994944⟩, 24, [], 24⟩

theorem line309 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 98895826 150994944 :=
  path (face J) hinv route309 (by decide +kernel)

/-- n = 86008 (mod 131072): B = 99081298 (mod 150994944), clock 24, endpoint 28246808 + 43046721 z. -/
def route310 : Chain :=
  ⟨⟨99081298, 150994944⟩, 24, [], 24⟩

theorem line310 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99081298 150994944 :=
  path (face J) hinv route310 (by decide +kernel)

/-- n = 86574 (mod 131072): B = 99733330 (mod 150994944), clock 24, endpoint 28432694 + 43046721 z. -/
def route311 : Chain :=
  ⟨⟨99733330, 150994944⟩, 24, [], 24⟩

theorem line311 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99733330 150994944 :=
  path (face J) hinv route311 (by decide +kernel)

/-- n = 86607 (mod 131072): B = 99771346 (mod 150994944), clock 24, endpoint 9481178 + 14348907 z. -/
def route312 : Chain :=
  ⟨⟨99771346, 150994944⟩, 24, [], 24⟩

theorem line312 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99771346 150994944 :=
  path (face J) hinv route312 (by decide +kernel)

/-- n = 86686 (mod 131072): B = 99862354 (mod 150994944), clock 24, endpoint 28469477 + 43046721 z. -/
def route313 : Chain :=
  ⟨⟨99862354, 150994944⟩, 24, [], 24⟩

theorem line313 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 99862354 150994944 :=
  path (face J) hinv route313 (by decide +kernel)

/-- n = 86919 (mod 131072): B = 100130770 (mod 150994944), clock 24, endpoint 85637999 + 129140163 z. -/
def route314 : Chain :=
  ⟨⟨100130770, 150994944⟩, 24, [], 24⟩

theorem line314 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100130770 150994944 :=
  path (face J) hinv route314 (by decide +kernel)

/-- n = 86982 (mod 131072): B = 100203346 (mod 150994944), clock 24, endpoint 3174077 + 4782969 z. -/
def route315 : Chain :=
  ⟨⟨100203346, 150994944⟩, 24, [], 24⟩

theorem line315 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100203346 150994944 :=
  path (face J) hinv route315 (by decide +kernel)

/-- n = 88311 (mod 131072): B = 101734354 (mod 150994944), clock 24, endpoint 9667721 + 14348907 z. -/
def route316 : Chain :=
  ⟨⟨101734354, 150994944⟩, 24, [], 24⟩

theorem line316 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101734354 150994944 :=
  path (face J) hinv route316 (by decide +kernel)

/-- n = 88409 (mod 131072): B = 101847250 (mod 150994944), clock 24, endpoint 9678449 + 14348907 z. -/
def route317 : Chain :=
  ⟨⟨101847250, 150994944⟩, 24, [], 24⟩

theorem line317 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101847250 150994944 :=
  path (face J) hinv route317 (by decide +kernel)

/-- n = 88494 (mod 131072): B = 101945170 (mod 150994944), clock 24, endpoint 29063261 + 43046721 z. -/
def route318 : Chain :=
  ⟨⟨101945170, 150994944⟩, 24, [], 24⟩

theorem line318 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 101945170 150994944 :=
  path (face J) hinv route318 (by decide +kernel)

/-- n = 89822 (mod 131072): B = 103475026 (mod 150994944), clock 24, endpoint 3277712 + 4782969 z. -/
def route319 : Chain :=
  ⟨⟨103475026, 150994944⟩, 24, [], 24⟩

theorem line319 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103475026 150994944 :=
  path (face J) hinv route319 (by decide +kernel)

/-- n = 90150 (mod 131072): B = 103852882 (mod 150994944), clock 24, endpoint 9869042 + 14348907 z. -/
def route320 : Chain :=
  ⟨⟨103852882, 150994944⟩, 24, [], 24⟩

theorem line320 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103852882 150994944 :=
  path (face J) hinv route320 (by decide +kernel)

/-- n = 90217 (mod 131072): B = 103930066 (mod 150994944), clock 24, endpoint 9876377 + 14348907 z. -/
def route321 : Chain :=
  ⟨⟨103930066, 150994944⟩, 24, [], 24⟩

theorem line321 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 103930066 150994944 :=
  path (face J) hinv route321 (by decide +kernel)

/-- n = 90422 (mod 131072): B = 104166226 (mod 150994944), clock 24, endpoint 29696456 + 43046721 z. -/
def route322 : Chain :=
  ⟨⟨104166226, 150994944⟩, 24, [], 24⟩

theorem line322 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104166226 150994944 :=
  path (face J) hinv route322 (by decide +kernel)

/-- n = 90431 (mod 131072): B = 104176594 (mod 150994944), clock 24, endpoint 9899804 + 14348907 z. -/
def route323 : Chain :=
  ⟨⟨104176594, 150994944⟩, 24, [], 24⟩

theorem line323 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104176594 150994944 :=
  path (face J) hinv route323 (by decide +kernel)

/-- n = 90455 (mod 131072): B = 104204242 (mod 150994944), clock 24, endpoint 9902432 + 14348907 z. -/
def route324 : Chain :=
  ⟨⟨104204242, 150994944⟩, 24, [], 24⟩

theorem line324 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104204242 150994944 :=
  path (face J) hinv route324 (by decide +kernel)

/-- n = 90885 (mod 131072): B = 104699602 (mod 150994944), clock 24, endpoint 3316502 + 4782969 z. -/
def route325 : Chain :=
  ⟨⟨104699602, 150994944⟩, 24, [], 24⟩

theorem line325 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104699602 150994944 :=
  path (face J) hinv route325 (by decide +kernel)

/-- n = 91013 (mod 131072): B = 104847058 (mod 150994944), clock 24, endpoint 3321173 + 4782969 z. -/
def route326 : Chain :=
  ⟨⟨104847058, 150994944⟩, 24, [], 24⟩

theorem line326 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104847058 150994944 :=
  path (face J) hinv route326 (by decide +kernel)

/-- n = 91096 (mod 131072): B = 104942674 (mod 150994944), clock 24, endpoint 29917811 + 43046721 z. -/
def route327 : Chain :=
  ⟨⟨104942674, 150994944⟩, 24, [], 24⟩

theorem line327 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 104942674 150994944 :=
  path (face J) hinv route327 (by decide +kernel)

/-- n = 91463 (mod 131072): B = 105365458 (mod 150994944), clock 24, endpoint 10012781 + 14348907 z. -/
def route328 : Chain :=
  ⟨⟨105365458, 150994944⟩, 24, [], 24⟩

theorem line328 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105365458 150994944 :=
  path (face J) hinv route328 (by decide +kernel)

/-- n = 91966 (mod 131072): B = 105944914 (mod 150994944), clock 24, endpoint 3355949 + 4782969 z. -/
def route329 : Chain :=
  ⟨⟨105944914, 150994944⟩, 24, [], 24⟩

theorem line329 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 105944914 150994944 :=
  path (face J) hinv route329 (by decide +kernel)

/-- n = 92947 (mod 131072): B = 107075026 (mod 150994944), clock 24, endpoint 10175240 + 14348907 z. -/
def route330 : Chain :=
  ⟨⟨107075026, 150994944⟩, 24, [], 24⟩

theorem line330 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107075026 150994944 :=
  path (face J) hinv route330 (by decide +kernel)

/-- n = 93191 (mod 131072): B = 107356114 (mod 150994944), clock 24, endpoint 30605852 + 43046721 z. -/
def route331 : Chain :=
  ⟨⟨107356114, 150994944⟩, 24, [], 24⟩

theorem line331 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107356114 150994944 :=
  path (face J) hinv route331 (by decide +kernel)

/-- n = 93415 (mod 131072): B = 107614162 (mod 150994944), clock 24, endpoint 276114764 + 387420489 z. -/
def route332 : Chain :=
  ⟨⟨107614162, 150994944⟩, 24, [], 24⟩

theorem line332 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 107614162 150994944 :=
  path (face J) hinv route332 (by decide +kernel)

/-- n = 94334 (mod 131072): B = 108672850 (mod 150994944), clock 24, endpoint 10327079 + 14348907 z. -/
def route333 : Chain :=
  ⟨⟨108672850, 150994944⟩, 24, [], 24⟩

theorem line333 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108672850 150994944 :=
  path (face J) hinv route333 (by decide +kernel)

/-- n = 94602 (mod 131072): B = 108981586 (mod 150994944), clock 24, endpoint 31069253 + 43046721 z. -/
def route334 : Chain :=
  ⟨⟨108981586, 150994944⟩, 24, [], 24⟩

theorem line334 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 108981586 150994944 :=
  path (face J) hinv route334 (by decide +kernel)

/-- n = 95109 (mod 131072): B = 109565650 (mod 150994944), clock 24, endpoint 10411922 + 14348907 z. -/
def route335 : Chain :=
  ⟨⟨109565650, 150994944⟩, 24, [], 24⟩

theorem line335 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109565650 150994944 :=
  path (face J) hinv route335 (by decide +kernel)

/-- n = 95464 (mod 131072): B = 109974610 (mod 150994944), clock 24, endpoint 10450784 + 14348907 z. -/
def route336 : Chain :=
  ⟨⟨109974610, 150994944⟩, 24, [], 24⟩

theorem line336 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 109974610 150994944 :=
  path (face J) hinv route336 (by decide +kernel)

/-- n = 95813 (mod 131072): B = 110376658 (mod 150994944), clock 24, endpoint 3496331 + 4782969 z. -/
def route337 : Chain :=
  ⟨⟨110376658, 150994944⟩, 24, [], 24⟩

theorem line337 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110376658 150994944 :=
  path (face J) hinv route337 (by decide +kernel)

/-- n = 95848 (mod 131072): B = 110416978 (mod 150994944), clock 24, endpoint 31478465 + 43046721 z. -/
def route338 : Chain :=
  ⟨⟨110416978, 150994944⟩, 24, [], 24⟩

theorem line338 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110416978 150994944 :=
  path (face J) hinv route338 (by decide +kernel)

/-- n = 96062 (mod 131072): B = 110663506 (mod 150994944), clock 24, endpoint 10516250 + 14348907 z. -/
def route339 : Chain :=
  ⟨⟨110663506, 150994944⟩, 24, [], 24⟩

theorem line339 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110663506 150994944 :=
  path (face J) hinv route339 (by decide +kernel)

/-- n = 96258 (mod 131072): B = 110889298 (mod 150994944), clock 24, endpoint 10537706 + 14348907 z. -/
def route340 : Chain :=
  ⟨⟨110889298, 150994944⟩, 24, [], 24⟩

theorem line340 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 110889298 150994944 :=
  path (face J) hinv route340 (by decide +kernel)

/-- n = 96414 (mod 131072): B = 111069010 (mod 150994944), clock 24, endpoint 31664351 + 43046721 z. -/
def route341 : Chain :=
  ⟨⟨111069010, 150994944⟩, 24, [], 24⟩

theorem line341 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111069010 150994944 :=
  path (face J) hinv route341 (by decide +kernel)

/-- n = 96823 (mod 131072): B = 111540178 (mod 150994944), clock 24, endpoint 31798676 + 43046721 z. -/
def route342 : Chain :=
  ⟨⟨111540178, 150994944⟩, 24, [], 24⟩

theorem line342 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111540178 150994944 :=
  path (face J) hinv route342 (by decide +kernel)

/-- n = 96941 (mod 131072): B = 111676114 (mod 150994944), clock 24, endpoint 10612478 + 14348907 z. -/
def route343 : Chain :=
  ⟨⟨111676114, 150994944⟩, 24, [], 24⟩

theorem line343 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 111676114 150994944 :=
  path (face J) hinv route343 (by decide +kernel)

/-- n = 97235 (mod 131072): B = 112014802 (mod 150994944), clock 24, endpoint 10644662 + 14348907 z. -/
def route344 : Chain :=
  ⟨⟨112014802, 150994944⟩, 24, [], 24⟩

theorem line344 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112014802 150994944 :=
  path (face J) hinv route344 (by decide +kernel)

/-- n = 97400 (mod 131072): B = 112204882 (mod 150994944), clock 24, endpoint 10662725 + 14348907 z. -/
def route345 : Chain :=
  ⟨⟨112204882, 150994944⟩, 24, [], 24⟩

theorem line345 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112204882 150994944 :=
  path (face J) hinv route345 (by decide +kernel)

/-- n = 97559 (mod 131072): B = 112388050 (mod 150994944), clock 24, endpoint 10680131 + 14348907 z. -/
def route346 : Chain :=
  ⟨⟨112388050, 150994944⟩, 24, [], 24⟩

theorem line346 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 112388050 150994944 :=
  path (face J) hinv route346 (by decide +kernel)

/-- n = 98334 (mod 131072): B = 113280850 (mod 150994944), clock 24, endpoint 32294918 + 43046721 z. -/
def route347 : Chain :=
  ⟨⟨113280850, 150994944⟩, 24, [], 24⟩

theorem line347 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 113280850 150994944 :=
  path (face J) hinv route347 (by decide +kernel)

/-- n = 98967 (mod 131072): B = 114010066 (mod 150994944), clock 24, endpoint 32502809 + 43046721 z. -/
def route348 : Chain :=
  ⟨⟨114010066, 150994944⟩, 24, [], 24⟩

theorem line348 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114010066 150994944 :=
  path (face J) hinv route348 (by decide +kernel)

/-- n = 99080 (mod 131072): B = 114140242 (mod 150994944), clock 24, endpoint 10846640 + 14348907 z. -/
def route349 : Chain :=
  ⟨⟨114140242, 150994944⟩, 24, [], 24⟩

theorem line349 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114140242 150994944 :=
  path (face J) hinv route349 (by decide +kernel)

/-- n = 99249 (mod 131072): B = 114334930 (mod 150994944), clock 24, endpoint 10865141 + 14348907 z. -/
def route350 : Chain :=
  ⟨⟨114334930, 150994944⟩, 24, [], 24⟩

theorem line350 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114334930 150994944 :=
  path (face J) hinv route350 (by decide +kernel)

/-- n = 99648 (mod 131072): B = 114794578 (mod 150994944), clock 24, endpoint 10908821 + 14348907 z. -/
def route351 : Chain :=
  ⟨⟨114794578, 150994944⟩, 24, [], 24⟩

theorem line351 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 114794578 150994944 :=
  path (face J) hinv route351 (by decide +kernel)

/-- n = 99831 (mod 131072): B = 115005394 (mod 150994944), clock 24, endpoint 10928855 + 14348907 z. -/
def route352 : Chain :=
  ⟨⟨115005394, 150994944⟩, 24, [], 24⟩

theorem line352 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115005394 150994944 :=
  path (face J) hinv route352 (by decide +kernel)

/-- n = 100142 (mod 131072): B = 115363666 (mod 150994944), clock 24, endpoint 32888702 + 43046721 z. -/
def route353 : Chain :=
  ⟨⟨115363666, 150994944⟩, 24, [], 24⟩

theorem line353 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115363666 150994944 :=
  path (face J) hinv route353 (by decide +kernel)

/-- n = 100267 (mod 131072): B = 115507666 (mod 150994944), clock 24, endpoint 3658862 + 4782969 z. -/
def route354 : Chain :=
  ⟨⟨115507666, 150994944⟩, 24, [], 24⟩

theorem line354 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 115507666 150994944 :=
  path (face J) hinv route354 (by decide +kernel)

/-- n = 100894 (mod 131072): B = 116229970 (mod 150994944), clock 24, endpoint 11045225 + 14348907 z. -/
def route355 : Chain :=
  ⟨⟨116229970, 150994944⟩, 24, [], 24⟩

theorem line355 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 116229970 150994944 :=
  path (face J) hinv route355 (by decide +kernel)

/-- n = 101926 (mod 131072): B = 117418834 (mod 150994944), clock 24, endpoint 11158202 + 14348907 z. -/
def route356 : Chain :=
  ⟨⟨117418834, 150994944⟩, 24, [], 24⟩

theorem line356 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117418834 150994944 :=
  path (face J) hinv route356 (by decide +kernel)

/-- n = 102238 (mod 131072): B = 117778258 (mod 150994944), clock 24, endpoint 100731215 + 129140163 z. -/
def route357 : Chain :=
  ⟨⟨117778258, 150994944⟩, 24, [], 24⟩

theorem line357 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117778258 150994944 :=
  path (face J) hinv route357 (by decide +kernel)

/-- n = 102247 (mod 131072): B = 117788626 (mod 150994944), clock 24, endpoint 33580028 + 43046721 z. -/
def route358 : Chain :=
  ⟨⟨117788626, 150994944⟩, 24, [], 24⟩

theorem line358 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117788626 150994944 :=
  path (face J) hinv route358 (by decide +kernel)

/-- n = 102319 (mod 131072): B = 117871570 (mod 150994944), clock 24, endpoint 3733742 + 4782969 z. -/
def route359 : Chain :=
  ⟨⟨117871570, 150994944⟩, 24, [], 24⟩

theorem line359 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 117871570 150994944 :=
  path (face J) hinv route359 (by decide +kernel)

/-- n = 102887 (mod 131072): B = 118525906 (mod 150994944), clock 24, endpoint 3754469 + 4782969 z. -/
def route360 : Chain :=
  ⟨⟨118525906, 150994944⟩, 24, [], 24⟩

theorem line360 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 118525906 150994944 :=
  path (face J) hinv route360 (by decide +kernel)

/-- n = 103380 (mod 131072): B = 119093842 (mod 150994944), clock 24, endpoint 11317376 + 14348907 z. -/
def route361 : Chain :=
  ⟨⟨119093842, 150994944⟩, 24, [], 24⟩

theorem line361 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119093842 150994944 :=
  path (face J) hinv route361 (by decide +kernel)

/-- n = 103768 (mod 131072): B = 119540818 (mod 150994944), clock 24, endpoint 34079555 + 43046721 z. -/
def route362 : Chain :=
  ⟨⟨119540818, 150994944⟩, 24, [], 24⟩

theorem line362 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119540818 150994944 :=
  path (face J) hinv route362 (by decide +kernel)

/-- n = 104006 (mod 131072): B = 119814994 (mod 150994944), clock 24, endpoint 34157720 + 43046721 z. -/
def route363 : Chain :=
  ⟨⟨119814994, 150994944⟩, 24, [], 24⟩

theorem line363 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 119814994 150994944 :=
  path (face J) hinv route363 (by decide +kernel)

/-- n = 104463 (mod 131072): B = 120341458 (mod 150994944), clock 24, endpoint 3811979 + 4782969 z. -/
def route364 : Chain :=
  ⟨⟨120341458, 150994944⟩, 24, [], 24⟩

theorem line364 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120341458 150994944 :=
  path (face J) hinv route364 (by decide +kernel)

/-- n = 104583 (mod 131072): B = 120479698 (mod 150994944), clock 24, endpoint 11449073 + 14348907 z. -/
def route365 : Chain :=
  ⟨⟨120479698, 150994944⟩, 24, [], 24⟩

theorem line365 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120479698 150994944 :=
  path (face J) hinv route365 (by decide +kernel)

/-- n = 104962 (mod 131072): B = 120916306 (mod 150994944), clock 24, endpoint 11490563 + 14348907 z. -/
def route366 : Chain :=
  ⟨⟨120916306, 150994944⟩, 24, [], 24⟩

theorem line366 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 120916306 150994944 :=
  path (face J) hinv route366 (by decide +kernel)

/-- n = 105310 (mod 131072): B = 121317202 (mod 150994944), clock 24, endpoint 11528660 + 14348907 z. -/
def route367 : Chain :=
  ⟨⟨121317202, 150994944⟩, 24, [], 24⟩

theorem line367 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121317202 150994944 :=
  path (face J) hinv route367 (by decide +kernel)

/-- n = 105471 (mod 131072): B = 121502674 (mod 150994944), clock 24, endpoint 3848762 + 4782969 z. -/
def route368 : Chain :=
  ⟨⟨121502674, 150994944⟩, 24, [], 24⟩

theorem line368 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121502674 150994944 :=
  path (face J) hinv route368 (by decide +kernel)

/-- n = 105576 (mod 131072): B = 121623634 (mod 150994944), clock 24, endpoint 34673339 + 43046721 z. -/
def route369 : Chain :=
  ⟨⟨121623634, 150994944⟩, 24, [], 24⟩

theorem line369 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121623634 150994944 :=
  path (face J) hinv route369 (by decide +kernel)

/-- n = 105829 (mod 131072): B = 121915090 (mod 150994944), clock 24, endpoint 11585477 + 14348907 z. -/
def route370 : Chain :=
  ⟨⟨121915090, 150994944⟩, 24, [], 24⟩

theorem line370 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121915090 150994944 :=
  path (face J) hinv route370 (by decide +kernel)

/-- n = 105855 (mod 131072): B = 121945042 (mod 150994944), clock 24, endpoint 3862775 + 4782969 z. -/
def route371 : Chain :=
  ⟨⟨121945042, 150994944⟩, 24, [], 24⟩

theorem line371 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121945042 150994944 :=
  path (face J) hinv route371 (by decide +kernel)

/-- n = 105875 (mod 131072): B = 121968082 (mod 150994944), clock 24, endpoint 34771538 + 43046721 z. -/
def route372 : Chain :=
  ⟨⟨121968082, 150994944⟩, 24, [], 24⟩

theorem line372 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 121968082 150994944 :=
  path (face J) hinv route372 (by decide +kernel)

/-- n = 105927 (mod 131072): B = 122027986 (mod 150994944), clock 24, endpoint 11596205 + 14348907 z. -/
def route373 : Chain :=
  ⟨⟨122027986, 150994944⟩, 24, [], 24⟩

theorem line373 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122027986 150994944 :=
  path (face J) hinv route373 (by decide +kernel)

/-- n = 106287 (mod 131072): B = 122442706 (mod 150994944), clock 24, endpoint 11635616 + 14348907 z. -/
def route374 : Chain :=
  ⟨⟨122442706, 150994944⟩, 24, [], 24⟩

theorem line374 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 122442706 150994944 :=
  path (face J) hinv route374 (by decide +kernel)

/-- n = 106771 (mod 131072): B = 123000274 (mod 150994944), clock 24, endpoint 3896201 + 4782969 z. -/
def route375 : Chain :=
  ⟨⟨123000274, 150994944⟩, 24, [], 24⟩

theorem line375 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123000274 150994944 :=
  path (face J) hinv route375 (by decide +kernel)

/-- n = 106782 (mod 131072): B = 123012946 (mod 150994944), clock 24, endpoint 11689805 + 14348907 z. -/
def route376 : Chain :=
  ⟨⟨123012946, 150994944⟩, 24, [], 24⟩

theorem line376 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123012946 150994944 :=
  path (face J) hinv route376 (by decide +kernel)

/-- n = 107154 (mod 131072): B = 123441490 (mod 150994944), clock 24, endpoint 35191586 + 43046721 z. -/
def route377 : Chain :=
  ⟨⟨123441490, 150994944⟩, 24, [], 24⟩

theorem line377 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123441490 150994944 :=
  path (face J) hinv route377 (by decide +kernel)

/-- n = 107285 (mod 131072): B = 123592402 (mod 150994944), clock 24, endpoint 3914957 + 4782969 z. -/
def route378 : Chain :=
  ⟨⟨123592402, 150994944⟩, 24, [], 24⟩

theorem line378 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 123592402 150994944 :=
  path (face J) hinv route378 (by decide +kernel)

/-- n = 108062 (mod 131072): B = 124487506 (mod 150994944), clock 24, endpoint 35489792 + 43046721 z. -/
def route379 : Chain :=
  ⟨⟨124487506, 150994944⟩, 24, [], 24⟩

theorem line379 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124487506 150994944 :=
  path (face J) hinv route379 (by decide +kernel)

/-- n = 108409 (mod 131072): B = 124887250 (mod 150994944), clock 24, endpoint 439553 + 531441 z. -/
def route380 : Chain :=
  ⟨⟨124887250, 150994944⟩, 24, [], 24⟩

theorem line380 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124887250 150994944 :=
  path (face J) hinv route380 (by decide +kernel)

/-- n = 108486 (mod 131072): B = 124975954 (mod 150994944), clock 24, endpoint 11876348 + 14348907 z. -/
def route381 : Chain :=
  ⟨⟨124975954, 150994944⟩, 24, [], 24⟩

theorem line381 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 124975954 150994944 :=
  path (face J) hinv route381 (by decide +kernel)

/-- n = 109374 (mod 131072): B = 125998930 (mod 150994944), clock 24, endpoint 3991187 + 4782969 z. -/
def route382 : Chain :=
  ⟨⟨125998930, 150994944⟩, 24, [], 24⟩

theorem line382 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 125998930 150994944 :=
  path (face J) hinv route382 (by decide +kernel)

/-- n = 109678 (mod 131072): B = 126349138 (mod 150994944), clock 24, endpoint 36020519 + 43046721 z. -/
def route383 : Chain :=
  ⟨⟨126349138, 150994944⟩, 24, [], 24⟩

theorem line383 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126349138 150994944 :=
  path (face J) hinv route383 (by decide +kernel)

/-- n = 109893 (mod 131072): B = 126596818 (mod 150994944), clock 24, endpoint 1336709 + 1594323 z. -/
def route384 : Chain :=
  ⟨⟨126596818, 150994944⟩, 24, [], 24⟩

theorem line384 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126596818 150994944 :=
  path (face J) hinv route384 (by decide +kernel)

/-- n = 109923 (mod 131072): B = 126631378 (mod 150994944), clock 24, endpoint 4011221 + 4782969 z. -/
def route385 : Chain :=
  ⟨⟨126631378, 150994944⟩, 24, [], 24⟩

theorem line385 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 126631378 150994944 :=
  path (face J) hinv route385 (by decide +kernel)

/-- n = 110328 (mod 131072): B = 127097938 (mod 150994944), clock 24, endpoint 36233993 + 43046721 z. -/
def route386 : Chain :=
  ⟨⟨127097938, 150994944⟩, 24, [], 24⟩

theorem line386 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127097938 150994944 :=
  path (face J) hinv route386 (by decide +kernel)

/-- n = 110459 (mod 131072): B = 127248850 (mod 150994944), clock 24, endpoint 1343594 + 1594323 z. -/
def route387 : Chain :=
  ⟨⟨127248850, 150994944⟩, 24, [], 24⟩

theorem line387 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127248850 150994944 :=
  path (face J) hinv route387 (by decide +kernel)

/-- n = 110734 (mod 131072): B = 127565650 (mod 150994944), clock 24, endpoint 12122444 + 14348907 z. -/
def route388 : Chain :=
  ⟨⟨127565650, 150994944⟩, 24, [], 24⟩

theorem line388 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127565650 150994944 :=
  path (face J) hinv route388 (by decide +kernel)

/-- n = 111006 (mod 131072): B = 127878994 (mod 150994944), clock 24, endpoint 36456662 + 43046721 z. -/
def route389 : Chain :=
  ⟨⟨127878994, 150994944⟩, 24, [], 24⟩

theorem line389 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127878994 150994944 :=
  path (face J) hinv route389 (by decide +kernel)

/-- n = 111011 (mod 131072): B = 127884754 (mod 150994944), clock 24, endpoint 1350308 + 1594323 z. -/
def route390 : Chain :=
  ⟨⟨127884754, 150994944⟩, 24, [], 24⟩

theorem line390 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 127884754 150994944 :=
  path (face J) hinv route390 (by decide +kernel)

/-- n = 111287 (mod 131072): B = 128202706 (mod 150994944), clock 24, endpoint 36548948 + 43046721 z. -/
def route391 : Chain :=
  ⟨⟨128202706, 150994944⟩, 24, [], 24⟩

theorem line391 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128202706 150994944 :=
  path (face J) hinv route391 (by decide +kernel)

/-- n = 111465 (mod 131072): B = 128407762 (mod 150994944), clock 24, endpoint 12202469 + 14348907 z. -/
def route392 : Chain :=
  ⟨⟨128407762, 150994944⟩, 24, [], 24⟩

theorem line392 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 128407762 150994944 :=
  path (face J) hinv route392 (by decide +kernel)

/-- n = 112878 (mod 131072): B = 130035538 (mod 150994944), clock 24, endpoint 12357155 + 14348907 z. -/
def route393 : Chain :=
  ⟨⟨130035538, 150994944⟩, 24, [], 24⟩

theorem line393 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130035538 150994944 :=
  path (face J) hinv route393 (by decide +kernel)

/-- n = 113714 (mod 131072): B = 130998610 (mod 150994944), clock 24, endpoint 37346024 + 43046721 z. -/
def route394 : Chain :=
  ⟨⟨130998610, 150994944⟩, 24, [], 24⟩

theorem line394 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 130998610 150994944 :=
  path (face J) hinv route394 (by decide +kernel)

/-- n = 114014 (mod 131072): B = 131344210 (mod 150994944), clock 24, endpoint 12481517 + 14348907 z. -/
def route395 : Chain :=
  ⟨⟨131344210, 150994944⟩, 24, [], 24⟩

theorem line395 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131344210 150994944 :=
  path (face J) hinv route395 (by decide +kernel)

/-- n = 114222 (mod 131072): B = 131583826 (mod 150994944), clock 24, endpoint 112538585 + 129140163 z. -/
def route396 : Chain :=
  ⟨⟨131583826, 150994944⟩, 24, [], 24⟩

theorem line396 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131583826 150994944 :=
  path (face J) hinv route396 (by decide +kernel)

/-- n = 114303 (mod 131072): B = 131677138 (mod 150994944), clock 24, endpoint 4171052 + 4782969 z. -/
def route397 : Chain :=
  ⟨⟨131677138, 150994944⟩, 24, [], 24⟩

theorem line397 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 131677138 150994944 :=
  path (face J) hinv route397 (by decide +kernel)

/-- n = 115091 (mod 131072): B = 132584914 (mod 150994944), clock 24, endpoint 4199807 + 4782969 z. -/
def route398 : Chain :=
  ⟨⟨132584914, 150994944⟩, 24, [], 24⟩

theorem line398 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132584914 150994944 :=
  path (face J) hinv route398 (by decide +kernel)

/-- n = 115311 (mod 131072): B = 132838354 (mod 150994944), clock 24, endpoint 4207835 + 4782969 z. -/
def route399 : Chain :=
  ⟨⟨132838354, 150994944⟩, 24, [], 24⟩

theorem line399 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 132838354 150994944 :=
  path (face J) hinv route399 (by decide +kernel)

/-- n = 115695 (mod 131072): B = 133280722 (mod 150994944), clock 24, endpoint 4221848 + 4782969 z. -/
def route400 : Chain :=
  ⟨⟨133280722, 150994944⟩, 24, [], 24⟩

theorem line400 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 133280722 150994944 :=
  path (face J) hinv route400 (by decide +kernel)

/-- n = 116503 (mod 131072): B = 134211538 (mod 150994944), clock 24, endpoint 38261990 + 43046721 z. -/
def route401 : Chain :=
  ⟨⟨134211538, 150994944⟩, 24, [], 24⟩

theorem line401 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134211538 150994944 :=
  path (face J) hinv route401 (by decide +kernel)

/-- n = 116882 (mod 131072): B = 134648146 (mod 150994944), clock 24, endpoint 38386460 + 43046721 z. -/
def route402 : Chain :=
  ⟨⟨134648146, 150994944⟩, 24, [], 24⟩

theorem line402 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134648146 150994944 :=
  path (face J) hinv route402 (by decide +kernel)

/-- n = 116994 (mod 131072): B = 134777170 (mod 150994944), clock 24, endpoint 38423243 + 43046721 z. -/
def route403 : Chain :=
  ⟨⟨134777170, 150994944⟩, 24, [], 24⟩

theorem line403 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134777170 150994944 :=
  path (face J) hinv route403 (by decide +kernel)

/-- n = 117125 (mod 131072): B = 134928082 (mod 150994944), clock 24, endpoint 4274030 + 4782969 z. -/
def route404 : Chain :=
  ⟨⟨134928082, 150994944⟩, 24, [], 24⟩

theorem line404 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 134928082 150994944 :=
  path (face J) hinv route404 (by decide +kernel)

/-- n = 117511 (mod 131072): B = 135372754 (mod 150994944), clock 24, endpoint 38593037 + 43046721 z. -/
def route405 : Chain :=
  ⟨⟨135372754, 150994944⟩, 24, [], 24⟩

theorem line405 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135372754 150994944 :=
  path (face J) hinv route405 (by decide +kernel)

/-- n = 117583 (mod 131072): B = 135455698 (mod 150994944), clock 24, endpoint 4290743 + 4782969 z. -/
def route406 : Chain :=
  ⟨⟨135455698, 150994944⟩, 24, [], 24⟩

theorem line406 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135455698 150994944 :=
  path (face J) hinv route406 (by decide +kernel)

/-- n = 117807 (mod 131072): B = 135713746 (mod 150994944), clock 24, endpoint 12896750 + 14348907 z. -/
def route407 : Chain :=
  ⟨⟨135713746, 150994944⟩, 24, [], 24⟩

theorem line407 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135713746 150994944 :=
  path (face J) hinv route407 (by decide +kernel)

/-- n = 117966 (mod 131072): B = 135896914 (mod 150994944), clock 24, endpoint 12914156 + 14348907 z. -/
def route408 : Chain :=
  ⟨⟨135896914, 150994944⟩, 24, [], 24⟩

theorem line408 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 135896914 150994944 :=
  path (face J) hinv route408 (by decide +kernel)

/-- n = 118082 (mod 131072): B = 136030546 (mod 150994944), clock 24, endpoint 12926855 + 14348907 z. -/
def route409 : Chain :=
  ⟨⟨136030546, 150994944⟩, 24, [], 24⟩

theorem line409 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136030546 150994944 :=
  path (face J) hinv route409 (by decide +kernel)

/-- n = 118234 (mod 131072): B = 136205650 (mod 150994944), clock 24, endpoint 38830484 + 43046721 z. -/
def route410 : Chain :=
  ⟨⟨136205650, 150994944⟩, 24, [], 24⟩

theorem line410 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136205650 150994944 :=
  path (face J) hinv route410 (by decide +kernel)

/-- n = 118399 (mod 131072): B = 136395730 (mod 150994944), clock 24, endpoint 12961559 + 14348907 z. -/
def route411 : Chain :=
  ⟨⟨136395730, 150994944⟩, 24, [], 24⟩

theorem line411 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136395730 150994944 :=
  path (face J) hinv route411 (by decide +kernel)

/-- n = 118751 (mod 131072): B = 136801234 (mod 150994944), clock 24, endpoint 39000278 + 43046721 z. -/
def route412 : Chain :=
  ⟨⟨136801234, 150994944⟩, 24, [], 24⟩

theorem line412 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136801234 150994944 :=
  path (face J) hinv route412 (by decide +kernel)

/-- n = 118802 (mod 131072): B = 136859986 (mod 150994944), clock 24, endpoint 39017027 + 43046721 z. -/
def route413 : Chain :=
  ⟨⟨136859986, 150994944⟩, 24, [], 24⟩

theorem line413 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136859986 150994944 :=
  path (face J) hinv route413 (by decide +kernel)

/-- n = 118922 (mod 131072): B = 136998226 (mod 150994944), clock 24, endpoint 39056438 + 43046721 z. -/
def route414 : Chain :=
  ⟨⟨136998226, 150994944⟩, 24, [], 24⟩

theorem line414 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 136998226 150994944 :=
  path (face J) hinv route414 (by decide +kernel)

/-- n = 119160 (mod 131072): B = 137272402 (mod 150994944), clock 24, endpoint 39134603 + 43046721 z. -/
def route415 : Chain :=
  ⟨⟨137272402, 150994944⟩, 24, [], 24⟩

theorem line415 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137272402 150994944 :=
  path (face J) hinv route415 (by decide +kernel)

/-- n = 119438 (mod 131072): B = 137592658 (mod 150994944), clock 24, endpoint 13075301 + 14348907 z. -/
def route416 : Chain :=
  ⟨⟨137592658, 150994944⟩, 24, [], 24⟩

theorem line416 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137592658 150994944 :=
  path (face J) hinv route416 (by decide +kernel)

/-- n = 119463 (mod 131072): B = 137621458 (mod 150994944), clock 24, endpoint 39234113 + 43046721 z. -/
def route417 : Chain :=
  ⟨⟨137621458, 150994944⟩, 24, [], 24⟩

theorem line417 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 137621458 150994944 :=
  path (face J) hinv route417 (by decide +kernel)

/-- n = 119902 (mod 131072): B = 138127186 (mod 150994944), clock 24, endpoint 13126097 + 14348907 z. -/
def route418 : Chain :=
  ⟨⟨138127186, 150994944⟩, 24, [], 24⟩

theorem line418 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138127186 150994944 :=
  path (face J) hinv route418 (by decide +kernel)

/-- n = 120574 (mod 131072): B = 138901330 (mod 150994944), clock 24, endpoint 13199663 + 14348907 z. -/
def route419 : Chain :=
  ⟨⟨138901330, 150994944⟩, 24, [], 24⟩

theorem line419 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 138901330 150994944 :=
  path (face J) hinv route419 (by decide +kernel)

/-- n = 120671 (mod 131072): B = 139013074 (mod 150994944), clock 24, endpoint 39630845 + 43046721 z. -/
def route420 : Chain :=
  ⟨⟨139013074, 150994944⟩, 24, [], 24⟩

theorem line420 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139013074 150994944 :=
  path (face J) hinv route420 (by decide +kernel)

/-- n = 120963 (mod 131072): B = 139349458 (mod 150994944), clock 24, endpoint 13242248 + 14348907 z. -/
def route421 : Chain :=
  ⟨⟨139349458, 150994944⟩, 24, [], 24⟩

theorem line421 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139349458 150994944 :=
  path (face J) hinv route421 (by decide +kernel)

/-- n = 121182 (mod 131072): B = 139601746 (mod 150994944), clock 24, endpoint 39798668 + 43046721 z. -/
def route422 : Chain :=
  ⟨⟨139601746, 150994944⟩, 24, [], 24⟩

theorem line422 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 139601746 150994944 :=
  path (face J) hinv route422 (by decide +kernel)

/-- n = 121679 (mod 131072): B = 140174290 (mod 150994944), clock 24, endpoint 13320632 + 14348907 z. -/
def route423 : Chain :=
  ⟨⟨140174290, 150994944⟩, 24, [], 24⟩

theorem line423 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 140174290 150994944 :=
  path (face J) hinv route423 (by decide +kernel)

/-- n = 122602 (mod 131072): B = 141237586 (mod 150994944), clock 24, endpoint 13421675 + 14348907 z. -/
def route424 : Chain :=
  ⟨⟨141237586, 150994944⟩, 24, [], 24⟩

theorem line424 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141237586 150994944 :=
  path (face J) hinv route424 (by decide +kernel)

/-- n = 123227 (mod 131072): B = 141957586 (mod 150994944), clock 24, endpoint 4496699 + 4782969 z. -/
def route425 : Chain :=
  ⟨⟨141957586, 150994944⟩, 24, [], 24⟩

theorem line425 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141957586 150994944 :=
  path (face J) hinv route425 (by decide +kernel)

/-- n = 123231 (mod 131072): B = 141962194 (mod 150994944), clock 24, endpoint 13490534 + 14348907 z. -/
def route426 : Chain :=
  ⟨⟨141962194, 150994944⟩, 24, [], 24⟩

theorem line426 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 141962194 150994944 :=
  path (face J) hinv route426 (by decide +kernel)

/-- n = 124019 (mod 131072): B = 142869970 (mod 150994944), clock 24, endpoint 13576799 + 14348907 z. -/
def route427 : Chain :=
  ⟨⟨142869970, 150994944⟩, 24, [], 24⟩

theorem line427 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142869970 150994944 :=
  path (face J) hinv route427 (by decide +kernel)

/-- n = 124062 (mod 131072): B = 142919506 (mod 150994944), clock 24, endpoint 122233556 + 129140163 z. -/
def route428 : Chain :=
  ⟨⟨142919506, 150994944⟩, 24, [], 24⟩

theorem line428 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 142919506 150994944 :=
  path (face J) hinv route428 (by decide +kernel)

/-- n = 124143 (mod 131072): B = 143012818 (mod 150994944), clock 24, endpoint 4530125 + 4782969 z. -/
def route429 : Chain :=
  ⟨⟨143012818, 150994944⟩, 24, [], 24⟩

theorem line429 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143012818 150994944 :=
  path (face J) hinv route429 (by decide +kernel)

/-- n = 124387 (mod 131072): B = 143293906 (mod 150994944), clock 24, endpoint 1513010 + 1594323 z. -/
def route430 : Chain :=
  ⟨⟨143293906, 150994944⟩, 24, [], 24⟩

theorem line430 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143293906 150994944 :=
  path (face J) hinv route430 (by decide +kernel)

/-- n = 124483 (mod 131072): B = 143404498 (mod 150994944), clock 24, endpoint 13627595 + 14348907 z. -/
def route431 : Chain :=
  ⟨⟨143404498, 150994944⟩, 24, [], 24⟩

theorem line431 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 143404498 150994944 :=
  path (face J) hinv route431 (by decide +kernel)

/-- n = 125094 (mod 131072): B = 144108370 (mod 150994944), clock 24, endpoint 13694483 + 14348907 z. -/
def route432 : Chain :=
  ⟨⟨144108370, 150994944⟩, 24, [], 24⟩

theorem line432 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144108370 150994944 :=
  path (face J) hinv route432 (by decide +kernel)

/-- n = 125316 (mod 131072): B = 144364114 (mod 150994944), clock 24, endpoint 4572929 + 4782969 z. -/
def route433 : Chain :=
  ⟨⟨144364114, 150994944⟩, 24, [], 24⟩

theorem line433 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144364114 150994944 :=
  path (face J) hinv route433 (by decide +kernel)

/-- n = 125719 (mod 131072): B = 144828370 (mod 150994944), clock 24, endpoint 4587635 + 4782969 z. -/
def route434 : Chain :=
  ⟨⟨144828370, 150994944⟩, 24, [], 24⟩

theorem line434 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144828370 150994944 :=
  path (face J) hinv route434 (by decide +kernel)

/-- n = 125784 (mod 131072): B = 144903250 (mod 150994944), clock 24, endpoint 13770020 + 14348907 z. -/
def route435 : Chain :=
  ⟨⟨144903250, 150994944⟩, 24, [], 24⟩

theorem line435 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 144903250 150994944 :=
  path (face J) hinv route435 (by decide +kernel)

/-- n = 126343 (mod 131072): B = 145547218 (mod 150994944), clock 24, endpoint 41493647 + 43046721 z. -/
def route436 : Chain :=
  ⟨⟨145547218, 150994944⟩, 24, [], 24⟩

theorem line436 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145547218 150994944 :=
  path (face J) hinv route436 (by decide +kernel)

/-- n = 126511 (mod 131072): B = 145740754 (mod 150994944), clock 24, endpoint 13849607 + 14348907 z. -/
def route437 : Chain :=
  ⟨⟨145740754, 150994944⟩, 24, [], 24⟩

theorem line437 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145740754 150994944 :=
  path (face J) hinv route437 (by decide +kernel)

/-- n = 126617 (mod 131072): B = 145862866 (mod 150994944), clock 24, endpoint 4620404 + 4782969 z. -/
def route438 : Chain :=
  ⟨⟨145862866, 150994944⟩, 24, [], 24⟩

theorem line438 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 145862866 150994944 :=
  path (face J) hinv route438 (by decide +kernel)

/-- n = 128239 (mod 131072): B = 147731410 (mod 150994944), clock 24, endpoint 14038778 + 14348907 z. -/
def route439 : Chain :=
  ⟨⟨147731410, 150994944⟩, 24, [], 24⟩

theorem line439 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147731410 150994944 :=
  path (face J) hinv route439 (by decide +kernel)

/-- n = 128376 (mod 131072): B = 147889234 (mod 150994944), clock 24, endpoint 4684592 + 4782969 z. -/
def route440 : Chain :=
  ⟨⟨147889234, 150994944⟩, 24, [], 24⟩

theorem line440 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147889234 150994944 :=
  path (face J) hinv route440 (by decide +kernel)

/-- n = 128435 (mod 131072): B = 147957202 (mod 150994944), clock 24, endpoint 14060234 + 14348907 z. -/
def route441 : Chain :=
  ⟨⟨147957202, 150994944⟩, 24, [], 24⟩

theorem line441 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 147957202 150994944 :=
  path (face J) hinv route441 (by decide +kernel)

/-- n = 128642 (mod 131072): B = 148195666 (mod 150994944), clock 24, endpoint 42248684 + 43046721 z. -/
def route442 : Chain :=
  ⟨⟨148195666, 150994944⟩, 24, [], 24⟩

theorem line442 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148195666 150994944 :=
  path (face J) hinv route442 (by decide +kernel)

/-- n = 129278 (mod 131072): B = 148928338 (mod 150994944), clock 24, endpoint 14152520 + 14348907 z. -/
def route443 : Chain :=
  ⟨⟨148928338, 150994944⟩, 24, [], 24⟩

theorem line443 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 148928338 150994944 :=
  path (face J) hinv route443 (by decide +kernel)

/-- n = 129791 (mod 131072): B = 149519314 (mod 150994944), clock 24, endpoint 14208680 + 14348907 z. -/
def route444 : Chain :=
  ⟨⟨149519314, 150994944⟩, 24, [], 24⟩

theorem line444 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 149519314 150994944 :=
  path (face J) hinv route444 (by decide +kernel)

/-- n = 130245 (mod 131072): B = 150042322 (mod 150994944), clock 24, endpoint 4752794 + 4782969 z. -/
def route445 : Chain :=
  ⟨⟨150042322, 150994944⟩, 24, [], 24⟩

theorem line445 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150042322 150994944 :=
  path (face J) hinv route445 (by decide +kernel)

/-- n = 130450 (mod 131072): B = 150278482 (mod 150994944), clock 24, endpoint 42842468 + 43046721 z. -/
def route446 : Chain :=
  ⟨⟨150278482, 150994944⟩, 24, [], 24⟩

theorem line446 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150278482 150994944 :=
  path (face J) hinv route446 (by decide +kernel)

/-- n = 130463 (mod 131072): B = 150293458 (mod 150994944), clock 24, endpoint 14282246 + 14348907 z. -/
def route447 : Chain :=
  ⟨⟨150293458, 150994944⟩, 24, [], 24⟩

theorem line447 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150293458 150994944 :=
  path (face J) hinv route447 (by decide +kernel)

/-- n = 130686 (mod 131072): B = 150550354 (mod 150994944), clock 24, endpoint 42919976 + 43046721 z. -/
def route448 : Chain :=
  ⟨⟨150550354, 150994944⟩, 24, [], 24⟩

theorem line448 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150550354 150994944 :=
  path (face J) hinv route448 (by decide +kernel)

/-- n = 130868 (mod 131072): B = 150760018 (mod 150994944), clock 24, endpoint 4775528 + 4782969 z. -/
def route449 : Chain :=
  ⟨⟨150760018, 150994944⟩, 24, [], 24⟩

theorem line449 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 150760018 150994944 :=
  path (face J) hinv route449 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow1Depth17
