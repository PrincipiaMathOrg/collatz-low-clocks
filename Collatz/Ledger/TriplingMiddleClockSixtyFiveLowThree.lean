import Collatz.Ledger.TriplingMiddleClockSixtyFiveReturn

namespace CollatzConjecture

open Function

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

private def middle65LowThreePath : List EarlySignedStep :=
  [⟨3692547648, 25, 0, 4, false, 3, 24, true⟩,
   ⟨15402988, 6, 7, 0, true, 24, 5, true⟩]

private theorem middle65LowThreeChecked :
    earlySignedCheck ⟨2 ^ 32 * 3850747, 2 ^ 32 * 25509168⟩ ⟨3850747, 25509168⟩
      0 (5, 3) ⟨3850760, 25509168⟩ middle65LowThreePath = true := by decide

private theorem middle65LowThreeResidue {D u v w : ℕ} (hD : 13 ≤ D)
    (hshape : 3 ^ D * u = 1 + 2 ^ 65 * v) (hscaled : v + 13 = 8 * w) (hw : Odd w) :
    w % 3188646 = 481345 := by
  have hdiv : (3 : ℕ) ^ 13 ∣ 3 ^ D * u := (Nat.pow_dvd_pow 3 hD).trans (dvd_mul_right _ _)
  have hsum : 1 + 2 ^ 65 * (8 * w) = 3 ^ D * u + 2 ^ 65 * 13 := by
    rw [← hscaled, hshape, mul_add]
    ring
  have he : Nat.ModEq (3 ^ 13) (1 + 2 ^ 65 * (8 * w)) (1 + 2 ^ 65 * (8 * 481345)) := by
    change (1 + 2 ^ 65 * (8 * w)) % 3 ^ 13 = (1 + 2 ^ 65 * (8 * 481345)) % 3 ^ 13
    rw [hsum, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, zero_add, Nat.mod_mod]
    decide
  have hc : Nat.Coprime (3 ^ 13) (2 ^ 65) :=
    ((by decide : Nat.Coprime 3 2).pow_left 13).pow_right 65
  have hmod := ((Nat.ModEq.add_left_cancel' 1 he).cancel_left_of_coprime hc).cancel_left_of_coprime
    (by decide : Nat.Coprime (3 ^ 13) 8)
  have hodd : Nat.ModEq 2 w 481345 := Nat.odd_iff.mp hw
  have hm := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 (3 ^ 13))).mp ⟨hodd, hmod⟩
  exact hm

/-- Two rational predecessors give a common upper iterate on the entire
third low clock-65 width, at every first-odd cofactor precision. -/
theorem triplingMiddle65_lowThreeComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v w : ℕ} (hscaled : v + 13 = 8 * w) (hres : w % 3188646 = 481345)
    (hraw : 2 ^ 32 * v ≤ b) (hbelow : TriplingAgreementBelowWith W P b) : P (v + 13) ↔ P v := by
  let k := w / 3188646
  have hw : w = 481345 + 3188646 * k := by rw [← hres]; exact (Nat.mod_add_div _ _).symm
  have hv : v = 3850747 + 25509168 * k := by omega
  have hval : v + 13 = 3850760 + 25509168 * k := by omega
  have hcost : (⟨2 ^ 32 * 3850747, 2 ^ 32 * 25509168⟩ : EarlySignedAffine).value k ≤ b := by
    change 2 ^ 32 * 3850747 + (2 ^ 32 * 25509168) * k ≤ b
    rw [mul_assoc, ← mul_add, ← hv]
    exact hraw
  have hcore := earlySignedCheck_sound hp hW middle65LowThreeChecked k hcost hbelow
  change P (3850760 + 25509168 * k) ↔ P (3850747 + 25509168 * k) at hcore
  rwa [← hval, ← hv] at hcore

theorem triplingAgreement_of_middle65LowThreeReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v w : ℕ} (hD : D = 31 ∨ D = 32) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 65 * v) (hscaled : v + 13 = 8 * w) (hw : Odd w)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) : P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hraw := triplingMiddle65_price (N := 40) (loss := 24) (C := 32) (d := d)
    (by omega : D ≤ 40) (by decide) (by decide) hphase hshape
  have hres := middle65LowThreeResidue (show 13 ≤ D by omega) hshape hscaled hw
  apply triplingMiddle65_join hp hphase hshape
  rw [triplingMiddle65_lowLanding hD hshape]
  exact triplingMiddle65_lowThreeComparison hp hW hscaled hres hraw hbelow

#print axioms triplingMiddle65_lowThreeComparison
#print axioms triplingAgreement_of_middle65LowThreeReturn

end CollatzConjecture
