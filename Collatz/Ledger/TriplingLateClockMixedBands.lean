import Collatz.Ledger.TriplingEarlySignedCutoff

namespace CollatzConjecture

private structure MixedClockChart where
  precision : ℕ
  index : ℕ
  path : List EarlySignedStep
  finish : ℕ × ℕ

private def MixedClockChart.seed (r : MixedClockChart) : ℕ := 46 + 729 * r.index

private def MixedClockChart.stride (r : MixedClockChart) : ℕ := 729 * 2 ^ r.precision

private def MixedClockChart.checked (r : MixedClockChart) : Bool :=
  let a := r.seed
  let s := r.stride
  earlySignedCheck ⟨2 ^ 28 * a, 2 ^ 28 * s⟩
    ⟨9 * a + 8, 9 * s⟩ 0 r.finish ⟨3 * a + 5, 3 * s⟩ r.path

private def mixedClockCharts : List MixedClockChart := [
  ⟨1, 1, [⟨99414, 8, 0, 3, true, 1, 8, true⟩, ⟨24867, 6, 0, 4, true, 3, 1, true⟩, ⟨49653, 7, 0, 4, false, 4, 5, true⟩, ⟨388, 0, 0, 0, false, 7, 0, true⟩, ⟨794394, 11, 0, 3, true, 0, 11, true⟩], (11, 1)⟩,
  ⟨2, 0, [⟨6102, 9, 0, 3, true, 1, 8, true⟩, ⟨1539, 7, 0, 4, true, 3, 1, true⟩, ⟨756, 6, 0, 3, false, 4, 3, true⟩, ⟨3006, 8, 0, 2, false, 0, 2, true⟩, ⟨12018, 10, 0, 1, false, 0, 2, true⟩], (10, 2)⟩,
  ⟨3, 6, [⟨70743, 7, 0, 1, false, 2, 6, true⟩, ⟨141483, 8, 0, 1, false, 2, 3, true⟩, ⟨1131741, 11, 0, 2, false, 8, 11, true⟩, ⟨2263473, 12, 0, 2, false, 2, 3, true⟩, ⟨1131735, 11, 0, 1, false, 4, 3, true⟩, ⟨2263467, 12, 0, 1, false, 2, 3, true⟩], (11, 2)⟩,
  ⟨4, 10, [⟨1878237, 12, 0, 2, false, 3, 11, true⟩, ⟨3756465, 13, 0, 2, false, 2, 3, true⟩, ⟨1878231, 12, 0, 1, false, 4, 3, true⟩, ⟨3756459, 13, 0, 1, false, 2, 3, true⟩], (13, 4)⟩,
  ⟨5, 18, [⟨421419, 10, 0, 1, true, 5, 10, true⟩, ⟨105355, 8, 0, 0, false, 2, 0, true⟩], (8, 5)⟩,
  ⟨6, 2, [⟨3082239, 17, 0, 3, true, 5, 16, true⟩, ⟨27091, 7, 2, 0, false, 10, 0, true⟩, ⟨1270, 1, 3, 0, true, 6, 0, true⟩], (1, 6)⟩
]

private theorem mixedClockCharts_checked : mixedClockCharts.all MixedClockChart.checked = true := by
  decide

private theorem mixedClockCharts_find : ∀ i : Fin 64, (46 + 729 * i.val) % 64 ≠ 0 →
    (mixedClockCharts.any fun r => decide (r.index = i.val % 2 ^ r.precision ∧ 2 ^ r.precision ∣ 64)) = true := by
  decide

/-- One affine comparison path covers each valuation from zero through five. -/
theorem triplingLateClockMixedBands_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hr : w % 729 = 46) (h64 : w % 64 ≠ 0)
    (hprice : 2 ^ 28 * w ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 * w + 5) ↔ P (9 * w + 8) := by
  let n := w / 729
  let i : Fin 64 := ⟨n % 64, Nat.mod_lt _ (by decide)⟩
  have hw : w = 46 + 729 * n := by dsimp only [n]; have := Nat.mod_add_div w 729; omega
  have hmod64 : (46 + 729 * i.val) % 64 = w % 64 := by
    have hs := Nat.mod_add_div n 64
    change (46 + 729 * (n % 64)) % 64 = w % 64
    omega
  obtain ⟨r, hmem, hfind⟩ := List.any_eq_true.mp (mixedClockCharts_find i (by rwa [hmod64]))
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
    simp only [MixedClockChart.seed, MixedClockChart.stride]
    ring
  have hchecked : r.checked = true := (List.all_eq_true.mp mixedClockCharts_checked) _ hmem
  have hbudget : (⟨2 ^ 28 * r.seed, 2 ^ 28 * r.stride⟩ : EarlySignedAffine).value j ≤ b := by
    change 2 ^ 28 * r.seed + 2 ^ 28 * r.stride * j ≤ b
    rw [mul_assoc, ← mul_add, ← hval]
    exact hprice
  have hpath := earlySignedCheck_sound hp hW hchecked j hbudget hbelow
  change (P (3 * r.seed + 5 + (3 * r.stride) * j) ↔ P (9 * r.seed + 8 + (9 * r.stride) * j)) at hpath
  rw [hval]
  convert hpath using 2 <;> ring

#print axioms triplingLateClockMixedBands_cofactor

end CollatzConjecture
