import Collatz.Ledger.TriplingEarlySignedCutoff

namespace CollatzConjecture

private structure EarlierClockChart where
  precision : ℕ
  index : ℕ
  path : List EarlySignedStep
  finish : ℕ × ℕ

private def EarlierClockChart.seed (r : EarlierClockChart) : ℕ := 570 + 729 * r.index

private def EarlierClockChart.stride (r : EarlierClockChart) : ℕ := 729 * 2 ^ r.precision

private def EarlierClockChart.checked (r : EarlierClockChart) : Bool :=
  let a := r.seed
  let s := r.stride
  earlySignedCheck ⟨2 ^ 29 * a, 2 ^ 29 * s⟩
    ⟨1 + 6 * a, 6 * s⟩ 0 r.finish ⟨1 + 2 * a, 2 * s⟩ r.path

private def earlierClockCharts : List EarlierClockChart := [
  ⟨3, 2, [⟨64911, 8, 0, 1, false, 0, 4, true⟩, ⟨129819, 9, 0, 1, false, 2, 3, true⟩, ⟨6085, 3, 1, 0, false, 9, 3, true⟩], (2, 3)⟩,
  ⟨2, 1, [⟨20793, 6, 0, 1, false, 1, 4, true⟩, ⟨166302, 9, 0, 2, false, 6, 9, true⟩, ⟨665202, 11, 0, 1, false, 0, 2, true⟩], (9, 1)⟩,
  ⟨3, 7, [⟨726174, 10, 0, 2, false, 4, 10, true⟩, ⟨2904690, 12, 0, 1, false, 0, 2, true⟩], (9, 1)⟩
]

private theorem earlierClockCharts_checked : earlierClockCharts.all EarlierClockChart.checked = true := by
  decide

private theorem earlierClockCharts_find : ∀ i : Fin 8, (570 + 729 * i.val) % 8 ≠ 5 →
    (570 + 729 * i.val) % 8 ≠ 0 → (570 + 729 * i.val) % 4 ≠ 2 →
    (earlierClockCharts.any fun r => decide (r.index = i.val % 2 ^ r.precision ∧ 2 ^ r.precision ∣ 8)) = true := by
  decide

/-- Three affine paths close the valuation-two lane and two
odd residue lanes of the clock-87 normalization. -/
theorem triplingLateClockEarlierCharts {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hr : w % 729 = 570) (h5 : w % 8 ≠ 5) (h0 : w % 8 ≠ 0) (h2 : w % 4 ≠ 2)
    (hprice : 2 ^ 29 * w ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (1 + 2 * w) ↔ P (1 + 6 * w) := by
  let n := w / 729
  let i : Fin 8 := ⟨n % 8, Nat.mod_lt _ (by decide)⟩
  have hw : w = 570 + 729 * n := by dsimp only [n]; have := Nat.mod_add_div w 729; omega
  have hmod8 : (570 + 729 * i.val) % 8 = w % 8 := by
    have hs := Nat.mod_add_div n 8
    change (570 + 729 * (n % 8)) % 8 = w % 8
    omega
  have hmod4 : (570 + 729 * i.val) % 4 = w % 4 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8), hmod8, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)]
  obtain ⟨r, hmem, hfind⟩ := List.any_eq_true.mp (earlierClockCharts_find i
    (by rwa [hmod8]) (by rwa [hmod8]) (by rwa [hmod4]))
  obtain ⟨hidx, hdvd⟩ := of_decide_eq_true hfind
  have hidx' : r.index = n % 2 ^ r.precision := by
    rw [hidx]
    exact Nat.mod_mod_of_dvd n hdvd
  let j := n / 2 ^ r.precision
  have hn : n = r.index + 2 ^ r.precision * j := by
    rw [hidx']
    exact (Nat.mod_add_div n (2 ^ r.precision)).symm
  have hval : w = r.seed + r.stride * j := by
    rw [hw, hn]
    simp only [EarlierClockChart.seed, EarlierClockChart.stride]
    ring
  have hchecked : r.checked = true := (List.all_eq_true.mp earlierClockCharts_checked) _ hmem
  have hbudget : (⟨2 ^ 29 * r.seed, 2 ^ 29 * r.stride⟩ : EarlySignedAffine).value j ≤ b := by
    change 2 ^ 29 * r.seed + 2 ^ 29 * r.stride * j ≤ b
    rw [mul_assoc, ← mul_add, ← hval]
    exact hprice
  have hpath := earlySignedCheck_sound hp hW hchecked j hbudget hbelow
  simpa only [EarlierClockChart.checked, EarlySignedAffine.value, hval, mul_add, mul_assoc, add_assoc] using hpath

#print axioms triplingLateClockEarlierCharts

end CollatzConjecture
