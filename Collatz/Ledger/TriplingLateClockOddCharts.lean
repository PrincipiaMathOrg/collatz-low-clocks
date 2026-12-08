import Collatz.Ledger.TriplingEarlySignedCutoff

namespace CollatzConjecture

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 700

private structure AdjacentOddChart where
  precision : ℕ
  index : ℕ
  steps : List EarlySignedStep
  finish : ℕ × ℕ

private def AdjacentOddChart.seed (r : AdjacentOddChart) : ℕ := 673 + 729 * r.index

private def AdjacentOddChart.stride (r : AdjacentOddChart) : ℕ := 729 * 2 ^ r.precision

private def AdjacentOddChart.checked (r : AdjacentOddChart) : Bool :=
  earlySignedCheck ⟨2 ^ 31 * r.seed, 2 ^ 31 * r.stride⟩
    ⟨r.seed + 1, r.stride⟩ 0 r.finish ⟨r.seed, r.stride⟩ r.steps

/-- Each row supplies ordinary joins and paid comparisons on an entire affine progression. -/
private def adjacentOddCharts : List AdjacentOddChart := [
  ⟨7, 0, [⟨253, 4, 1, 0, true, 5, 2, true⟩], (0, 3)⟩,
  ⟨7, 2, [⟨545373, 15, 0, 4, true, 4, 12, true⟩], (8, 0)⟩,
  ⟨7, 4, [], (5, 5)⟩,
  ⟨7, 6, [⟨631, 4, 0, 0, true, 5, 2, true⟩], (0, 3)⟩,
  ⟨7, 8, [⟨832683, 14, 0, 1, true, 1, 8, true⟩, ⟨416343, 13, 0, 1, true, 3, 2, true⟩, ⟨832689, 14, 0, 2, true, 1, 2, true⟩, ⟨416349, 13, 0, 2, true, 3, 2, true⟩], (6, 0)⟩,
  ⟨7, 10, [⟨1019307, 14, 0, 1, true, 1, 8, true⟩, ⟨509655, 13, 0, 1, true, 3, 2, true⟩, ⟨1019313, 14, 0, 2, true, 1, 2, true⟩, ⟨509661, 13, 0, 2, true, 3, 2, true⟩], (6, 0)⟩,
  ⟨7, 12, [⟨602964, 13, 0, 4, true, 1, 7, true⟩, ⟨37692, 9, 0, 3, false, 4, 0, true⟩], (4, 2)⟩,
  ⟨7, 16, [], (7, 7)⟩,
  ⟨7, 18, [⟨3531357, 15, 0, 4, true, 4, 12, true⟩], (8, 0)⟩,
  ⟨7, 20, [⟨1952427, 14, 0, 1, true, 1, 8, true⟩, ⟨976215, 13, 0, 1, true, 3, 2, true⟩, ⟨1952433, 14, 0, 2, true, 1, 2, true⟩, ⟨976221, 13, 0, 2, true, 3, 2, true⟩], (6, 0)⟩,
  ⟨7, 22, [⟨2139051, 14, 0, 1, true, 1, 8, true⟩, ⟨1069527, 13, 0, 1, true, 3, 2, true⟩, ⟨2139057, 14, 0, 2, true, 1, 2, true⟩, ⟨1069533, 13, 0, 2, true, 3, 2, true⟩], (6, 0)⟩,
  ⟨7, 24, [⟨6814, 4, 1, 0, true, 6, 3, true⟩], (0, 3)⟩,
  ⟨7, 26, [⟨2512299, 14, 0, 1, true, 1, 8, true⟩, ⟨1256151, 13, 0, 1, true, 3, 2, true⟩, ⟨2512305, 14, 0, 2, true, 1, 2, true⟩, ⟨1256157, 13, 0, 2, true, 3, 2, true⟩], (6, 0)⟩,
  ⟨7, 28, [⟨1349460, 13, 0, 4, true, 1, 7, true⟩, ⟨84348, 9, 0, 3, false, 4, 0, true⟩], (4, 2)⟩,
  ⟨7, 30, [⟨2818, 4, 0, 0, true, 6, 3, true⟩], (0, 3)⟩,
  ⟨7, 32, [⟨9001, 4, 1, 0, true, 5, 2, true⟩], (0, 3)⟩,
  ⟨7, 34, [⟨6517341, 15, 0, 4, true, 4, 12, true⟩], (8, 0)⟩,
  ⟨7, 36, [], (5, 5)⟩,
  ⟨7, 38, [⟨3547, 4, 0, 0, true, 5, 2, true⟩], (0, 3)⟩,
  ⟨7, 40, [⟨11188, 4, 1, 0, true, 7, 4, true⟩], (0, 3)⟩,
  ⟨7, 42, [⟨4005291, 14, 0, 1, true, 1, 8, true⟩, ⟨2002647, 13, 0, 1, true, 3, 2, true⟩, ⟨4005297, 14, 0, 2, true, 1, 2, true⟩, ⟨2002653, 13, 0, 2, true, 3, 2, true⟩], (6, 0)⟩,
  ⟨7, 44, [], (6, 6)⟩,
  ⟨7, 46, [⟨4378539, 14, 0, 1, true, 1, 8, true⟩, ⟨2189271, 13, 0, 1, true, 3, 2, true⟩, ⟨4378545, 14, 0, 2, true, 1, 2, true⟩, ⟨2189277, 13, 0, 2, true, 3, 2, true⟩], (6, 0)⟩,
  ⟨7, 48, [⟨2282580, 13, 0, 4, true, 1, 7, true⟩, ⟨142668, 9, 0, 3, false, 4, 0, true⟩], (4, 2)⟩,
  ⟨7, 50, [⟨9503325, 15, 0, 4, true, 4, 12, true⟩], (8, 0)⟩,
  ⟨7, 52, [⟨4938411, 14, 0, 1, true, 1, 8, true⟩, ⟨2469207, 13, 0, 1, true, 3, 2, true⟩, ⟨4938417, 14, 0, 2, true, 1, 2, true⟩, ⟨2469213, 13, 0, 2, true, 3, 2, true⟩], (6, 0)⟩,
  ⟨7, 54, [⟨5125035, 14, 0, 1, true, 1, 8, true⟩, ⟨2562519, 13, 0, 1, true, 3, 2, true⟩, ⟨5125041, 14, 0, 2, true, 1, 2, true⟩, ⟨2562525, 13, 0, 2, true, 3, 2, true⟩], (6, 0)⟩,
  ⟨7, 56, [⟨2655828, 13, 0, 4, true, 1, 7, true⟩, ⟨165996, 9, 0, 3, false, 4, 0, true⟩], (4, 2)⟩,
  ⟨7, 58, [⟨5498283, 14, 0, 1, true, 1, 8, true⟩, ⟨2749143, 13, 0, 1, true, 3, 2, true⟩, ⟨5498289, 14, 0, 2, true, 1, 2, true⟩, ⟨2749149, 13, 0, 2, true, 3, 2, true⟩], (6, 0)⟩,
  ⟨7, 60, [⟨2842452, 13, 0, 4, true, 1, 7, true⟩, ⟨177660, 9, 0, 3, false, 4, 0, true⟩], (4, 2)⟩,
  ⟨7, 62, [⟨2935764, 13, 0, 4, true, 1, 7, true⟩, ⟨1434, 2, 0, 1, false, 11, 0, true⟩], (0, 5)⟩,
  ⟨7, 64, [⟨17749, 4, 1, 0, true, 5, 2, true⟩], (0, 3)⟩,
  ⟨7, 66, [⟨12489309, 15, 0, 4, true, 4, 12, true⟩], (8, 0)⟩,
  ⟨7, 68, [], (5, 5)⟩,
  ⟨7, 70, [⟨6463, 4, 0, 0, true, 5, 2, true⟩], (0, 3)⟩,
  ⟨7, 72, [⟨6804651, 14, 0, 1, true, 1, 8, true⟩, ⟨3402327, 13, 0, 1, true, 3, 2, true⟩, ⟨6804657, 14, 0, 2, true, 1, 2, true⟩, ⟨3402333, 13, 0, 2, true, 3, 2, true⟩], (6, 0)⟩,
  ⟨7, 74, [⟨6991275, 14, 0, 1, true, 1, 8, true⟩, ⟨3495639, 13, 0, 1, true, 3, 2, true⟩, ⟨6991281, 14, 0, 2, true, 1, 2, true⟩, ⟨3495645, 13, 0, 2, true, 3, 2, true⟩], (6, 0)⟩,
  ⟨7, 76, [⟨3588948, 13, 0, 4, true, 1, 7, true⟩, ⟨224316, 9, 0, 3, false, 4, 0, true⟩], (4, 2)⟩,
  ⟨7, 80, [⟨3775572, 13, 0, 4, true, 1, 7, true⟩, ⟨235980, 9, 0, 3, false, 4, 0, true⟩], (4, 2)⟩,
  ⟨7, 82, [⟨483627, 10, 0, 1, false, 7, 10, true⟩], (6, 3)⟩,
  ⟨7, 84, [⟨7924395, 14, 0, 1, true, 1, 8, true⟩, ⟨3962199, 13, 0, 1, true, 3, 2, true⟩, ⟨7924401, 14, 0, 2, true, 1, 2, true⟩, ⟨3962205, 13, 0, 2, true, 3, 2, true⟩], (6, 0)⟩,
  ⟨7, 86, [⟨8111019, 14, 0, 1, true, 1, 8, true⟩, ⟨4055511, 13, 0, 1, true, 3, 2, true⟩, ⟨8111025, 14, 0, 2, true, 1, 2, true⟩, ⟨4055517, 13, 0, 2, true, 3, 2, true⟩], (6, 0)⟩,
  ⟨7, 88, [⟨24310, 4, 1, 0, true, 6, 3, true⟩], (0, 3)⟩,
  ⟨7, 90, [⟨8484267, 14, 0, 1, true, 1, 8, true⟩, ⟨4242135, 13, 0, 1, true, 3, 2, true⟩, ⟨8484273, 14, 0, 2, true, 1, 2, true⟩, ⟨4242141, 13, 0, 2, true, 3, 2, true⟩], (6, 0)⟩,
  ⟨7, 92, [], (7, 7)⟩,
  ⟨7, 94, [⟨8650, 4, 0, 0, true, 6, 3, true⟩], (0, 3)⟩,
  ⟨7, 96, [⟨26497, 4, 1, 0, true, 5, 2, true⟩], (0, 3)⟩,
  ⟨7, 98, [⟨576909, 10, 0, 3, true, 7, 10, true⟩], (3, 0)⟩,
  ⟨7, 100, [], (5, 5)⟩,
  ⟨7, 102, [⟨9379, 4, 0, 0, true, 5, 2, true⟩], (0, 3)⟩,
  ⟨7, 104, [⟨4895316, 13, 0, 4, true, 1, 7, true⟩, ⟨305964, 9, 0, 3, false, 4, 0, true⟩], (4, 2)⟩,
  ⟨7, 106, [⟨9977259, 14, 0, 1, true, 1, 8, true⟩, ⟨4988631, 13, 0, 1, true, 3, 2, true⟩, ⟨9977265, 14, 0, 2, true, 1, 2, true⟩, ⟨4988637, 13, 0, 2, true, 3, 2, true⟩], (6, 0)⟩,
  ⟨7, 108, [], (6, 6)⟩,
  ⟨7, 110, [⟨10108, 4, 0, 0, true, 7, 4, true⟩], (0, 3)⟩,
  ⟨7, 112, [⟨5268564, 13, 0, 4, true, 1, 7, true⟩, ⟨329292, 9, 0, 3, false, 4, 0, true⟩], (4, 2)⟩,
  ⟨7, 114, [⟨167563, 8, 0, 0, true, 7, 8, true⟩, ⟨670251, 10, 0, 1, false, 0, 2, true⟩], (6, 3)⟩,
  ⟨7, 116, [⟨10910379, 14, 0, 1, true, 1, 8, true⟩, ⟨5455191, 13, 0, 1, true, 3, 2, true⟩, ⟨10910385, 14, 0, 2, true, 1, 2, true⟩, ⟨5455197, 13, 0, 2, true, 3, 2, true⟩], (6, 0)⟩,
  ⟨7, 118, [⟨11097003, 14, 0, 1, true, 1, 8, true⟩, ⟨5548503, 13, 0, 1, true, 3, 2, true⟩, ⟨11097009, 14, 0, 2, true, 1, 2, true⟩, ⟨5548509, 13, 0, 2, true, 3, 2, true⟩], (6, 0)⟩,
  ⟨7, 120, [⟨5641812, 13, 0, 4, true, 1, 7, true⟩, ⟨352620, 9, 0, 3, false, 4, 0, true⟩], (4, 2)⟩,
  ⟨7, 122, [⟨6301, 0, 2, 0, true, 7, 0, true⟩], (0, 7)⟩,
  ⟨7, 124, [⟨5828436, 13, 0, 4, true, 1, 7, true⟩, ⟨364284, 9, 0, 3, false, 4, 0, true⟩], (4, 2)⟩,
  ⟨7, 126, [⟨5921748, 13, 0, 4, true, 1, 7, true⟩, ⟨2892, 2, 0, 1, false, 11, 0, true⟩], (0, 5)⟩,
  ⟨9, 14, [⟨696276, 15, 0, 4, true, 1, 7, true⟩], (14, 8)⟩,
  ⟨9, 78, [⟨7364523, 16, 0, 1, true, 1, 8, true⟩, ⟨1841131, 14, 0, 0, false, 2, 0, true⟩, ⟨6213817, 11, 3, 0, false, 3, 0, true⟩, ⟨27307, 0, 5, 0, true, 11, 0, true⟩, ⟨7192, 6, 0, 0, true, 0, 6, true⟩], (0, 3)⟩,
  ⟨9, 206, [⟨18856, 6, 0, 0, true, 8, 5, true⟩], (0, 3)⟩,
  ⟨9, 270, [⟨12640212, 15, 0, 4, true, 1, 7, true⟩], (14, 8)⟩,
  ⟨9, 462, [⟨42184, 6, 0, 0, true, 8, 5, true⟩], (0, 3)⟩,
  ⟨10, 142, [⟨26672922, 18, 0, 3, false, 1, 9, true⟩, ⟨106691670, 20, 0, 2, false, 0, 2, true⟩, ⟨426766674, 22, 0, 1, false, 0, 2, true⟩, ⟨20004688, 16, 1, 0, true, 6, 0, true⟩, ⟨13024, 7, 0, 0, true, 9, 0, true⟩], (0, 3)⟩,
  ⟨10, 334, [⟨62504730, 18, 0, 3, false, 1, 9, true⟩, ⟨250018902, 20, 0, 2, false, 0, 2, true⟩, ⟨1000075602, 22, 0, 1, false, 0, 2, true⟩, ⟨46878544, 16, 1, 0, true, 6, 0, true⟩, ⟨30520, 7, 0, 0, true, 9, 0, true⟩], (0, 3)⟩,
  ⟨10, 654, [⟨59680, 7, 0, 0, true, 10, 7, true⟩], (0, 3)⟩,
  ⟨10, 846, [⟨79028139, 17, 0, 1, true, 1, 8, true⟩, ⟨19757035, 15, 0, 0, false, 2, 0, true⟩, ⟨66679993, 12, 3, 0, false, 3, 0, true⟩, ⟨926110, 9, 1, 0, true, 12, 9, true⟩, ⟨77176, 7, 0, 0, true, 2, 0, true⟩], (0, 3)⟩
]

private theorem adjacentOddCharts_checked : adjacentOddCharts.all AdjacentOddChart.checked = true := by
  decide

private def adjacentFind (precision r : ℕ) : Bool :=
  adjacentOddCharts.any fun c => decide (c.precision = precision ∧ c.index = r)

private theorem adjacentFind128 : ∀ r : Fin 128, r.val % 2 = 0 →
    (673 + 729 * r.val) % 64 ≠ 63 → adjacentFind 7 r.val = true := by decide

private theorem adjacentFind512 : ∀ r : Fin 512, (673 + 729 * r.val) % 64 = 63 →
    (673 + 729 * r.val) % 512 ≠ 255 → (673 + 729 * r.val) % 512 ≠ 447 →
    (673 + 729 * r.val) % 512 ≠ 511 → adjacentFind 9 r.val = true := by decide

private theorem adjacentFind1024 : ∀ r : Fin 1024,
    (673 + 729 * r.val) % 512 = 255 ∨ (673 + 729 * r.val) % 512 = 447 →
    adjacentFind 10 r.val = true := by decide

private theorem adjacentChart_mod {x s n m M : ℕ} (hm : m ∣ M) :
    (x + s * (n % M)) % m = (x + s * n) % m := by
  rw [Nat.add_mod x, Nat.add_mod x (s * n), Nat.mul_mod s (n % M), Nat.mul_mod s n,
    Nat.mod_mod_of_dvd n hm]

private theorem adjacentFind_of_index {n Y : ℕ} (hY : Y = 673 + 729 * n)
    (hn : n % 2 = 0) (h511 : Y % 512 ≠ 511) : ∃ k, adjacentFind k (n % 2 ^ k) = true := by
  by_cases h63 : Y % 64 = 63
  · by_cases hodd : Y % 512 = 255 ∨ Y % 512 = 447
    · refine ⟨10, adjacentFind1024 ⟨n % 1024, Nat.mod_lt _ (by decide)⟩ ?_⟩
      change (673 + 729 * (n % 1024)) % 512 = 255 ∨ (673 + 729 * (n % 1024)) % 512 = 447
      rwa [adjacentChart_mod (by decide : 512 ∣ 1024), ← hY]
    · refine ⟨9, adjacentFind512 ⟨n % 512, Nat.mod_lt _ (by decide)⟩ ?_ ?_ ?_ ?_⟩
      · change (673 + 729 * (n % 512)) % 64 = 63
        rwa [adjacentChart_mod (by decide : 64 ∣ 512), ← hY]
      · change (673 + 729 * (n % 512)) % 512 ≠ 255
        rw [adjacentChart_mod (by decide : 512 ∣ 512), ← hY]
        exact fun h => hodd (Or.inl h)
      · change (673 + 729 * (n % 512)) % 512 ≠ 447
        rw [adjacentChart_mod (by decide : 512 ∣ 512), ← hY]
        exact fun h => hodd (Or.inr h)
      · change (673 + 729 * (n % 512)) % 512 ≠ 511
        rwa [adjacentChart_mod (by decide : 512 ∣ 512), ← hY]
  · refine ⟨7, adjacentFind128 ⟨n % 128, Nat.mod_lt _ (by decide)⟩ ?_ ?_⟩
    · change (n % 128) % 2 = 0
      rwa [Nat.mod_mod_of_dvd n (by decide : 2 ∣ 128)]
    · change (673 + 729 * (n % 128)) % 64 ≠ 63
      rwa [adjacentChart_mod (by decide : 64 ∣ 128), ← hY]

/-- All odd cofactors outside the long negative-one prefix admit a bounded affine comparison path. -/
theorem triplingLateClockOddCharts {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b Y : ℕ} (ho : Odd Y) (hr : Y % 729 = 673) (h511 : Y % 512 ≠ 511)
    (hprice : 2 ^ 31 * Y ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P Y ↔ P (Y + 1) := by
  let n := Y / 729
  have hY : Y = 673 + 729 * n := by dsimp only [n]; have := Nat.mod_add_div Y 729; omega
  have hn : n % 2 = 0 := by have := Nat.odd_iff.mp ho; omega
  obtain ⟨k, hk⟩ := adjacentFind_of_index hY hn h511
  obtain ⟨r, hmem, hmatch⟩ := List.any_eq_true.mp hk
  obtain ⟨hk', hn'⟩ := of_decide_eq_true hmatch
  let j := n / 2 ^ k
  have hnSplit : n = r.index + 2 ^ k * j := by
    rw [hn']
    exact (Nat.mod_add_div n (2 ^ k)).symm
  have hreplay : Y = r.seed + r.stride * j := by
    rw [hY, hnSplit]
    dsimp only [AdjacentOddChart.seed, AdjacentOddChart.stride]
    rw [hk']
    ring
  have hbudget : (⟨2 ^ 31 * r.seed, 2 ^ 31 * r.stride⟩ : EarlySignedAffine).value j ≤ b := by
    change 2 ^ 31 * r.seed + 2 ^ 31 * r.stride * j ≤ b
    rw [mul_assoc, ← mul_add, ← hreplay]
    exact hprice
  have hchecked : r.checked = true := (List.all_eq_true.mp adjacentOddCharts_checked) _ hmem
  have hpath := earlySignedCheck_sound hp hW hchecked j hbudget hbelow
  rw [hreplay]
  simpa only [EarlySignedAffine.value, add_assoc, add_comm 1, add_left_comm 1, add_right_comm] using hpath

#print axioms triplingLateClockOddCharts

end CollatzConjecture
