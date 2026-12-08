import Collatz.Ledger.TriplingEarlySignedCutoff
import Collatz.Ledger.TriplingUpperEvenHelper

namespace CollatzConjecture

open Function

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private theorem middleThresholdRows : ∀ D : Fin 41, ∀ phase : Bool, 5 ≤ D.val →
    (triplingUpperEvenHelperThreshold (D.val - 3 + phase.toNat) D.val = 77 ↔ 35 ≤ D.val) := by
  decide

/-- Exactly the six highest middle phases reach the existing cutoff 77,
at either admissible depth. -/
theorem triplingUpperEvenHelperThreshold_eq77_iff {d D : ℕ} (hD : 5 ≤ D) (hmax : D ≤ 40)
    (hphase : D = d + 2 ∨ D = d + 3) :
    triplingUpperEvenHelperThreshold d D = 77 ↔ 35 ≤ D := by
  rcases hphase with h | h
  · have hd : D - 3 + true.toNat = d := by simp; omega
    simpa only [hd] using middleThresholdRows ⟨D, by omega⟩ true hD
  · have hd : D - 3 + false.toNat = d := by simp; omega
    simpa only [hd] using middleThresholdRows ⟨D, by omega⟩ false hD

/-- With `v = 5 + 54 * k`, the anchor is `(27 * v - 1) / 2 = 67 + 729 * k`.
All six comparisons are used in reverse. -/
private def middleClockSeventySixPath : List EarlySignedStep := [
  ⟨1457, 10, 0, 4, true, 1, 10, true⟩,
  ⟨769, 9, 0, 4, true, 10, 9, true⟩,
  ⟨253, 7, 0, 4, true, 9, 7, true⟩,
  ⟨257, 6, 0, 2, true, 7, 6, true⟩,
  ⟨34, 3, 0, 1, true, 6, 3, true⟩,
  ⟨1154, 8, 0, 4, true, 3, 8, true⟩
]

private theorem middleClockSeventySixPath_checked :
    earlySignedCheck ⟨2 ^ 28 * 5, 2 ^ 28 * 54⟩ ⟨5, 54⟩ 67
      (8, 1) ⟨137, 1458⟩ middleClockSeventySixPath = true := by decide

/-- The first mixed positive phase on this ternary progression attaches
directly to the cofactor at the full cap. -/
theorem triplingMiddleClock76_positivePhase {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b v : ℕ} (hmod : v % 27 = 5) (hv : Odd v) (hprice : 2 ^ 28 * v ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (27 * v + 2) ↔ P v := by
  let k := v / 54
  have hq := Nat.mod_add_div v 27
  have ho := Nat.odd_iff.mp hv
  have hv' : v = 5 + 54 * k := by dsimp [k]; omega
  have hcost : (⟨2 ^ 28 * 5, 2 ^ 28 * 54⟩ : EarlySignedAffine).value k ≤ b := by
    rw [EarlySignedAffine.value, mul_assoc, ← mul_add, ← hv']
    exact hprice
  rw [show 27 * v + 2 = 137 + 1458 * k by omega, hv']
  exact earlySignedCheck_sound hp hW middleClockSeventySixPath_checked k hcost hbelow

private theorem middleClock76_residue {D u v : ℕ} (hD : 3 ≤ D)
    (hshape : 3 ^ D * u = 1 + 2 ^ 76 * v) : v % 27 = 5 := by
  have hdiv : (27 : ℕ) ∣ 3 ^ D * u := (Nat.pow_dvd_pow 3 hD).trans (dvd_mul_right _ _)
  have hmod : Nat.ModEq 27 (1 + 2 ^ 76 * v) (1 + 2 ^ 76 * 5) := by
    change (1 + 2 ^ 76 * v) % 27 = (1 + 2 ^ 76 * 5) % 27
    rw [← hshape, Nat.mod_eq_zero_of_dvd hdiv]
    decide
  exact (Nat.ModEq.add_left_cancel' 1 hmod).cancel_left_of_coprime
    ((by decide : Nat.Coprime 27 2).pow_right 76)

private theorem middleClock76_price {d D u v : ℕ} (hmax : D ≤ 40)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ 76 * v) :
    2 ^ 28 * v ≤ 2 ^ d * u := by
  have hpow : 3 ^ D ≤ (2 : ℕ) ^ (2 * D) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have hcoeff : 3 ^ D * 2 ^ 28 ≤ 2 ^ (d + 76) := by
    have hn : 2 * D + 28 ≤ d + 76 := by omega
    calc
      _ ≤ (2 : ℕ) ^ (2 * D) * 2 ^ 28 := Nat.mul_le_mul_right _ hpow
      _ = 2 ^ (2 * D + 28) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (d + 76) := Nat.pow_le_pow_right (by decide) hn
  have hbase : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 76) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  calc
    _ = (3 ^ D * 2 ^ 28) * v := by ring
    _ ≤ 2 ^ (d + 76) * v := Nat.mul_le_mul_right v hcoeff
    _ ≤ 3 ^ D * (2 ^ d * u) := by rw [hbase]; exact Nat.le_add_left _ _

private theorem middleClock76_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a z clock : ℕ} (h : shortcutStep^[clock] a = z) : P a ↔ P z := by
  subst z
  induction clock with
  | zero => rfl
  | succ clock ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Clock 76 always returns on the twelve middle depth-and-phase profiles
that previously required clock 77. -/
theorem triplingAgreement_of_middleClockSeventySix {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hD : 35 ≤ D) (hmax : D ≤ 40) (hphase : D = d + 2 ∨ D = d + 3)
    (hshape : 3 ^ D * u = 1 + 2 ^ 76 * v) (hv : Odd v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hprofile : Nonempty (TriplingUpperHalvingLanding D 75 2) := by
    have ht : triplingUpperHalvingClock D = 75 := by interval_cases D <;> decide
    have hE : triplingUpperHalvingExcess D = 2 := by interval_cases D <;> decide
    simpa only [ht, hE] using triplingUpperHalving_landing (by omega : 2 ≤ D) (by omega : D ≤ 42)
  obtain ⟨profile⟩ := hprofile
  have hland := triplingUpperHalving_lift (H := 1) profile hshape
  have hnext : shortcutStep^[1] (1 + 2 ^ 1 * (3 ^ 2 * v)) = 27 * v + 2 := by
    rw [shortcutIterate_add_pow]
    change 2 + 3 * (3 ^ 2 * v) = _
    ring
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hx
    rw [hx, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 76 * v by positivity)) hshape
  have hleft := (middleClock76_label hp (shortcutFork_halvings d u)).trans
    ((middleClock76_label hp hland).trans (middleClock76_label hp hnext))
  have hright := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 76) hphase hshape
  have hmiddle := triplingMiddleClock76_positivePhase hp hW (middleClock76_residue (by omega) hshape)
    hv (middleClock76_price hmax hphase hshape) hbelow
  exact hleft.trans (hmiddle.trans hright.symm)

#print axioms triplingUpperEvenHelperThreshold_eq77_iff
#print axioms triplingMiddleClock76_positivePhase
#print axioms triplingAgreement_of_middleClockSeventySix

end CollatzConjecture
