import Collatz.Ledger.TriplingEarlySignedCutoff

namespace CollatzConjecture

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private structure LateClockShortChart where
  index : ℕ
  path : List EarlySignedStep
  finish : ℕ × ℕ

private def LateClockShortChart.seed (r : LateClockShortChart) : ℕ := 103 + 729 * r.index

private def LateClockShortChart.stride : ℕ := 729 * 64

private def LateClockShortChart.checked (r : LateClockShortChart) : Bool :=
  let a := r.seed
  let s := LateClockShortChart.stride
  earlySignedCheck ⟨2 ^ 32 * a, 2 ^ 32 * s⟩
    ⟨9 * a - 1, 9 * s⟩ 0 r.finish ⟨2 * a, 2 * s⟩ r.path

private def lateClockShortCharts : List LateClockShortChart := [
  ⟨0, [⟨414, 8, 0, 2, true, 2, 3, true⟩, ⟨6588, 12, 0, 3, false, 1, 5, true⟩], (8, 2)⟩,
  ⟨2, [], (7, 6)⟩,
  ⟨3, [⟨1172313, 15, 0, 4, true, 2, 10, true⟩], (13, 4)⟩,
  ⟨4, [⟨193215, 12, 0, 1, false, 1, 6, true⟩, ⟨7642, 1, 4, 0, true, 11, 0, true⟩], (1, 6)⟩,
  ⟨5, [⟨959391, 14, 0, 3, false, 3, 10, true⟩], (13, 5)⟩,
  ⟨6, [⟨3358, 4, 1, 0, false, 4, 1, true⟩], (3, 5)⟩,
  ⟨7, [⟨1332639, 14, 0, 3, false, 2, 9, true⟩], (12, 4)⟩,
  ⟨8, [⟨23742, 8, 0, 2, true, 2, 3, true⟩, ⟨379836, 12, 0, 3, false, 1, 5, true⟩], (8, 2)⟩,
  ⟨9, [⟨1666, 4, 0, 0, false, 4, 1, true⟩, ⟨8434, 0, 4, 0, false, 4, 0, true⟩, ⟨6823740, 16, 0, 1, true, 0, 16, true⟩], (10, 0)⟩,
  ⟨10, [⟨5545, 4, 1, 0, false, 3, 0, true⟩], (4, 6)⟩,
  ⟨11, [⟨4158297, 15, 0, 4, true, 2, 10, true⟩], (12, 3)⟩,
  ⟨12, [⟨290028357, 21, 0, 4, false, 1, 15, true⟩, ⟨145014165, 20, 0, 3, false, 2, 1, true⟩, ⟨6797539, 14, 1, 0, false, 6, 0, true⟩, ⟨1911808, 9, 3, 0, true, 5, 0, true⟩], (9, 6)⟩,
  ⟨13, [⟨4904793, 15, 0, 4, true, 3, 11, true⟩, ⟨78478335, 19, 0, 3, true, 6, 10, true⟩], (13, 0)⟩,
  ⟨14, [⟨7732, 4, 1, 0, false, 5, 2, true⟩], (4, 6)⟩,
  ⟨15, [⟨2825631, 14, 0, 3, false, 2, 9, true⟩], (11, 3)⟩,
  ⟨16, [⟨47070, 8, 0, 2, true, 2, 3, true⟩, ⟨753084, 12, 0, 3, false, 1, 5, true⟩], (8, 2)⟩,
  ⟨17, [⟨6397785, 15, 0, 4, true, 5, 13, true⟩, ⟨102366207, 19, 0, 3, true, 6, 10, true⟩], (13, 0)⟩,
  ⟨18, [⟨3385503, 14, 0, 3, false, 1, 8, true⟩], (12, 4)⟩,
  ⟨19, [⟨111627, 9, 0, 2, false, 2, 4, true⟩, ⟨5887, 0, 3, 0, false, 9, 0, true⟩], (0, 6)⟩,
  ⟨20, [⟨58734, 8, 0, 2, true, 2, 3, true⟩, ⟨939708, 12, 0, 3, false, 1, 5, true⟩], (9, 3)⟩,
  ⟨21, [⟨3945375, 14, 0, 3, false, 3, 10, true⟩], (12, 4)⟩,
  ⟨22, [⟨129123, 9, 0, 2, false, 1, 3, true⟩], (8, 5)⟩,
  ⟨23, [⟨4318623, 14, 0, 3, false, 2, 9, true⟩], (14, 6)⟩,
  ⟨24, [⟨70398, 8, 0, 2, true, 2, 3, true⟩, ⟨1126332, 12, 0, 3, false, 1, 5, true⟩], (8, 2)⟩,
  ⟨25, [⟨4691871, 14, 0, 3, false, 4, 11, true⟩], (14, 6)⟩,
  ⟨26, [⟨14293, 4, 1, 0, false, 3, 0, true⟩], (2, 4)⟩,
  ⟨27, [⟨10130265, 15, 0, 4, true, 2, 10, true⟩], (12, 3)⟩,
  ⟨28, [⟨5770, 1, 2, 0, false, 7, 1, true⟩], (0, 5)⟩,
  ⟨29, [⟨10876761, 15, 0, 4, true, 3, 11, true⟩, ⟨174029823, 19, 0, 3, true, 6, 10, true⟩], (13, 0)⟩,
  ⟨30, [⟨5624991, 14, 0, 3, false, 1, 8, true⟩], (10, 2)⟩,
  ⟨31, [⟨5811615, 14, 0, 3, false, 2, 9, true⟩], (11, 3)⟩,
  ⟨32, [⟨93726, 8, 0, 2, true, 2, 3, true⟩, ⟨1499580, 12, 0, 3, false, 1, 5, true⟩], (8, 2)⟩,
  ⟨34, [⟨6371487, 14, 0, 3, false, 1, 8, true⟩], (14, 6)⟩,
  ⟨35, [⟨13116249, 15, 0, 4, true, 2, 10, true⟩], (13, 4)⟩,
  ⟨36, [⟨421554, 10, 0, 1, false, 2, 5, true⟩, ⟨44461, 2, 3, 0, false, 8, 0, true⟩], (2, 6)⟩,
  ⟨37, [⟨6931359, 14, 0, 3, false, 3, 10, true⟩], (14, 6)⟩,
  ⟨38, [⟨20854, 4, 1, 0, false, 4, 1, true⟩], (4, 6)⟩,
  ⟨39, [⟨7304607, 14, 0, 3, false, 2, 9, true⟩], (12, 4)⟩,
  ⟨40, [⟨117054, 8, 0, 2, true, 2, 3, true⟩, ⟨1872828, 12, 0, 3, false, 1, 5, true⟩], (8, 2)⟩,
  ⟨41, [⟨479872, 10, 0, 0, false, 4, 7, true⟩, ⟨5758462, 12, 1, 0, false, 0, 2, true⟩, ⟨69101542, 14, 2, 0, false, 0, 2, true⟩], (13, 5)⟩,
  ⟨42, [⟨23041, 4, 1, 0, false, 3, 0, true⟩], (3, 5)⟩,
  ⟨43, [⟨16102233, 15, 0, 4, true, 2, 10, true⟩], (12, 3)⟩,
  ⟨44, [⟨514866, 10, 0, 1, false, 2, 5, true⟩], (10, 6)⟩,
  ⟨45, [⟨16848729, 15, 0, 4, true, 3, 11, true⟩, ⟨269581311, 19, 0, 3, true, 6, 10, true⟩], (13, 0)⟩,
  ⟨46, [⟨8610975, 14, 0, 3, false, 1, 8, true⟩], (10, 2)⟩,
  ⟨47, [⟨8797599, 14, 0, 3, false, 2, 9, true⟩], (11, 3)⟩,
  ⟨48, [⟨140382, 8, 0, 2, true, 2, 3, true⟩, ⟨2246076, 12, 0, 3, false, 1, 5, true⟩], (8, 2)⟩,
  ⟨49, [⟨573184, 10, 0, 0, false, 5, 8, true⟩, ⟨6878206, 12, 1, 0, false, 0, 2, true⟩, ⟨82538470, 14, 2, 0, false, 0, 2, true⟩], (14, 6)⟩,
  ⟨50, [⟨9357471, 14, 0, 3, false, 1, 8, true⟩], (12, 4)⟩,
  ⟨51, [⟨19088217, 15, 0, 4, true, 2, 10, true⟩], (15, 6)⟩,
  ⟨52, [⟨152046, 8, 0, 2, true, 2, 3, true⟩, ⟨2432700, 12, 0, 3, false, 1, 5, true⟩], (9, 3)⟩,
  ⟨53, [⟨9917343, 14, 0, 3, false, 3, 10, true⟩], (12, 4)⟩,
  ⟨54, [⟨315747, 9, 0, 2, false, 1, 3, true⟩], (9, 6)⟩,
  ⟨55, [⟨5653, 0, 2, 0, false, 7, 0, true⟩], (0, 6)⟩,
  ⟨56, [⟨163710, 8, 0, 2, true, 2, 3, true⟩, ⟨2619324, 12, 0, 3, false, 1, 5, true⟩], (8, 2)⟩,
  ⟨57, [⟨10663839, 14, 0, 3, false, 4, 11, true⟩], (13, 5)⟩,
  ⟨58, [⟨31789, 4, 1, 0, false, 3, 0, true⟩], (2, 4)⟩,
  ⟨59, [⟨22074201, 15, 0, 4, true, 2, 10, true⟩], (12, 3)⟩,
  ⟨60, [⟨12331, 1, 2, 0, false, 6, 0, true⟩], (1, 6)⟩,
  ⟨61, [⟨22820697, 15, 0, 4, true, 3, 11, true⟩, ⟨365132799, 19, 0, 3, true, 6, 10, true⟩], (13, 0)⟩,
  ⟨62, [⟨11596959, 14, 0, 3, false, 1, 8, true⟩], (10, 2)⟩,
  ⟨63, [⟨11783583, 14, 0, 3, false, 2, 9, true⟩], (11, 3)⟩
]

private theorem lateClockShortCharts_checked : lateClockShortCharts.all LateClockShortChart.checked = true := by
  decide

private theorem lateClockShortCharts_find : ∀ i : Fin 64, (103 + 729 * i.val) % 32 ≠ 0 →
    (lateClockShortCharts.any fun r => decide (r.index = i.val)) = true := by
  decide

/-- Exact affine joins for every reference cofactor outside the multiples of 32. -/
theorem triplingLateClockShortCharts {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hr : w % 729 = 103) (h32 : w % 32 ≠ 0)
    (hprice : 2 ^ 32 * w ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w) ↔ P (9 * w - 1) := by
  let n := w / 729
  let i : Fin 64 := ⟨n % 64, Nat.mod_lt _ (by decide)⟩
  have hw : w = 103 + 729 * n := by dsimp only [n]; have := Nat.mod_add_div w 729; omega
  have hmod : (103 + 729 * i.val) % 32 ≠ 0 := by
    have hsplit := Nat.mod_add_div n 64
    have he : (103 + 729 * i.val) % 32 = w % 32 := by
      change (103 + 729 * (n % 64)) % 32 = w % 32
      omega
    simpa only [he] using h32
  obtain ⟨r, hmem, hfind⟩ := List.any_eq_true.mp (lateClockShortCharts_find i hmod)
  have hidx : r.index = n % 64 := of_decide_eq_true hfind
  let j := n / 64
  have hn : n = r.index + 64 * j := by rw [hidx]; exact (Nat.mod_add_div n 64).symm
  have hval : w = r.seed + LateClockShortChart.stride * j := by
    rw [hw, hn]
    simp only [LateClockShortChart.seed, LateClockShortChart.stride]
    ring
  have hchecked : r.checked = true := (List.all_eq_true.mp lateClockShortCharts_checked) _ hmem
  have hbudget : (⟨2 ^ 32 * r.seed, 2 ^ 32 * LateClockShortChart.stride⟩ : EarlySignedAffine).value j ≤ b := by
    change 2 ^ 32 * r.seed + 2 ^ 32 * LateClockShortChart.stride * j ≤ b
    rw [mul_assoc, ← mul_add, ← hval]
    exact hprice
  have hpath := earlySignedCheck_sound hp hW hchecked j hbudget hbelow
  change P (2 * r.seed + (2 * LateClockShortChart.stride) * j) ↔
    P (9 * r.seed - 1 + (9 * LateClockShortChart.stride) * j) at hpath
  rw [hval, mul_add, mul_add, ← mul_assoc, ← mul_assoc]
  have ha : 0 < r.seed := by dsimp [LateClockShortChart.seed]; omega
  convert hpath using 2 <;> omega

#print axioms triplingLateClockShortCharts

end CollatzConjecture
