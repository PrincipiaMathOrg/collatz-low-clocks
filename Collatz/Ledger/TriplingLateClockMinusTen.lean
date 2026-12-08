import Collatz.Ledger.TriplingEarlySignedCutoff

namespace CollatzConjecture

set_option maxRecDepth 12000

/-- At index `k`, the signed anchor is `344 + 729 * k`. The four
comparisons use helpers `29413 + 62208 * k`, `17847748 + 37748736 * k`,
`4461760 + 9437184 * k`, and `240935050 + 509607936 * k`. -/
private def lateMinusTenPath (entryClock : ℕ) : List EarlySignedStep := [
  ⟨175, 8, 0, 1, false, entryClock, 8, true⟩,
  ⟨2827012, 22, 0, 4, false, 8, 22, true⟩,
  ⟨692416, 20, 0, 4, false, 22, 20, true⟩,
  ⟨1384862, 21, 0, 1, true, 20, 21, true⟩
]

private theorem lateMinusTen_checked :
    earlySignedCheck ⟨2 ^ 36 * 6205, 2 ^ 36 * 13122⟩ ⟨55835, 118098⟩ 344
      (21, 1) ⟨6205, 13122⟩ (lateMinusTenPath 1) = true := by decide

/-- Four comparisons join `X` and `9 * X - 10` at the full rank cap
throughout the progression `X = 6205 + 13122 * k`. -/
theorem triplingLateClock_minusTenOfResidue6205 {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b X : ℕ} (hmod : X % 13122 = 6205) (hprice : 2 ^ 36 * X ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P X ↔ P (9 * X - 10) := by
  let k := X / 13122
  have hX : X = 6205 + 13122 * k := by
    rw [← hmod]
    exact (Nat.mod_add_div X 13122).symm
  have houter : 9 * X - 10 = 55835 + 118098 * k := by omega
  have hcost : (⟨2 ^ 36 * 6205, 2 ^ 36 * 13122⟩ : EarlySignedAffine).value k ≤ b := by
    rw [EarlySignedAffine.value, mul_assoc, ← mul_add, ← hX]
    exact hprice
  rw [houter, hX]
  exact earlySignedCheck_sound hp hW lateMinusTen_checked k hcost hbelow

private theorem lateMinusTenLane_checked :
    earlySignedCheck ⟨2 ^ 39 * 2757, 2 ^ 39 * 5832⟩ ⟨16543, 34992⟩ 344
      (21, 4) ⟨5515, 11664⟩ (lateMinusTenPath 4) = true := by decide

/-- The remaining odd lane of clock 87 uses the same four comparisons
after four ordinary steps on each arm. -/
theorem triplingLateClock_minusTenLane {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hmod : w % 729 = 570) (hphase : w % 8 = 5) (hprice : 2 ^ 39 * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (1 + 2 * w) ↔ P (1 + 6 * w) := by
  let k := w / 5832
  have hrem := Nat.mod_add_div w 729
  have hw : w = 2757 + 5832 * k := by
    dsimp [k]
    omega
  have hcost : (⟨2 ^ 39 * 2757, 2 ^ 39 * 5832⟩ : EarlySignedAffine).value k ≤ b := by
    rw [EarlySignedAffine.value, mul_assoc, ← mul_add, ← hw]
    exact hprice
  have hpath := earlySignedCheck_sound hp hW lateMinusTenLane_checked k hcost hbelow
  rw [show 1 + 2 * w = 5515 + 11664 * k by omega,
      show 1 + 6 * w = 16543 + 34992 * k by omega]
  exact hpath

#print axioms triplingLateClock_minusTenOfResidue6205
#print axioms triplingLateClock_minusTenLane

end CollatzConjecture
