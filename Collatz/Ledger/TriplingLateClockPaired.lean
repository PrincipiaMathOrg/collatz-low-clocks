import Collatz.Ledger.TriplingLateClockPairedCharts
import Collatz.Ledger.TriplingLateClockOffsetOdd
import Collatz.Ledger.TriplingLateClockEightEntry
import Collatz.Ledger.TriplingUpperHalvingProfiles

namespace CollatzConjecture

open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem pairedClockLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {l x y : ℕ} (h : shortcutStep^[l] x = y) : P x ↔ P y := by
  subst y
  induction l with
  | zero => rfl
  | succ l ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem pairedClockLanding {D u v : ℕ} (hD : D = 41 ∨ D = 42)
    (hshape : 3 ^ D * u = 1 + 2 ^ 84 * v) :
    3 * shortcutStep^[84] u = 16 + v := by
  obtain ⟨u₀, v₀, heq, hv₀, hland, hslope⟩ :
      ∃ u₀ v₀ : ℕ, 3 ^ D * u₀ = 1 + 2 ^ 84 * v₀ ∧ v₀ < 3 ^ D ∧
        3 * shortcutStep^[84] u₀ = 16 + v₀ ∧ 3 * shortcutSlope 84 u₀ = 3 ^ D := by
    rcases hD with rfl | rfl
    · exact ⟨18149614196173337383176523, 34223088902752884023, by decide, by decide,
        by decide, by decide⟩
    · exact ⟨18945080141280490324591385, 107169081657094456829, by decide, by decide,
        by decide, by decide⟩
  have hmod : Nat.ModEq (3 ^ D) (1 + 2 ^ 84 * v) (1 + 2 ^ 84 * v₀) := by
    rw [← hshape, ← heq]
    change (3 ^ D * u) % 3 ^ D = (3 ^ D * u₀) % 3 ^ D
    simp
  have hcop : Nat.Coprime (3 ^ D) (2 ^ 84) := ((by decide : Nat.Coprime 3 2).pow_left D).pow_right 84
  have hvmod := (Nat.ModEq.add_left_cancel' 1 hmod).cancel_left_of_coprime hcop
  change v % 3 ^ D = v₀ % 3 ^ D at hvmod
  rw [Nat.mod_eq_of_lt hv₀] at hvmod
  let k := v / 3 ^ D
  have hv : v = v₀ + 3 ^ D * k := by rw [← hvmod]; exact (Nat.mod_add_div v (3 ^ D)).symm
  have hu : u = u₀ + 2 ^ 84 * k := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ D)
    rw [mul_add, heq, hshape, hv]
    ring
  rw [hu, shortcutIterate_add_pow, hv, mul_add, ← mul_assoc, hland, hslope]
  ac_rfl

private theorem pairedClockCofactor {D u v : ℕ} (hD : 9 ≤ D) (hv : Odd v)
    (hshape : 3 ^ D * u = 1 + 2 ^ 84 * v) :
    ∃ w : ℕ, 0 < w ∧ w % 6561 = 2009 ∧ v = 6 * w + 5 := by
  have hdiv : (19683 : ℕ) ∣ 3 ^ D * u := (Nat.pow_dvd_pow 3 hD).trans (dvd_mul_right _ _)
  have hvmod₀ : Nat.ModEq 19683 (1 + 2 ^ 84 * v) (1 + 2 ^ 84 * 12059) := by
    change (1 + 2 ^ 84 * v) % 19683 = (1 + 2 ^ 84 * 12059) % 19683
    rw [← hshape, Nat.mod_eq_zero_of_dvd hdiv]
    decide
  have hvmod := (Nat.ModEq.add_left_cancel' 1 hvmod₀).cancel_left_of_coprime
    ((by decide : Nat.Coprime 19683 2).pow_right 84)
  change v % 19683 = 12059 at hvmod
  clear hvmod₀ hdiv hshape
  let j := v / 19683
  let k := j / 2
  have hj : v = 12059 + 19683 * j := by dsimp [j]; have := Nat.mod_add_div v 19683; omega
  have hp := Nat.odd_iff.mp hv
  have hje : j % 2 = 0 := by omega
  have hjk : j = 2 * k := by dsimp [k]; omega
  refine ⟨2009 + 6561 * k, by omega, ?_, by omega⟩
  rw [Nat.add_mul_mod_self_left]

private theorem pairedClockPrice {d D u v w : ℕ}
    (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hshape : 3 ^ D * u = 1 + 2 ^ 84 * v) (hw : v = 6 * w + 5) :
    2 ^ 59 * w ≤ 2 ^ d * u := by
  have hcoeff : 2 ^ 59 * 3 ^ D ≤ 6 * 2 ^ (d + 84) := by
    rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
  have hB : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 84) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  calc
    3 ^ D * (2 ^ 59 * w) = (2 ^ 59 * 3 ^ D) * w := by ring
    _ ≤ (6 * 2 ^ (d + 84)) * w := Nat.mul_le_mul_right w hcoeff
    _ = 2 ^ (d + 84) * (6 * w) := by ring
    _ ≤ 2 ^ (d + 84) * v := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 3 ^ D * (2 ^ d * u) := by rw [hB]; exact Nat.le_add_left _ _

private theorem pairedClockSteps (w : ℕ) :
    shortcutStep (2 * w + 7) = 3 * w + 11 ∧ shortcutStep (6 * w + 5) = 9 * w + 8 := by
  have hl : Odd (2 * w + 7) := Nat.odd_iff.mpr (by omega)
  have hr : Odd (6 * w + 5) := Nat.odd_iff.mpr (by omega)
  simp only [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hl),
    ite_eq_right (Nat.not_even_iff_odd.mpr hr)]
  omega

private theorem pairedClockLabels {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hwpos : 0 < w) (hwmod : w % 6561 = 2009) (hprice : 2 ^ 59 * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w + 7) ↔ P (6 * w + 5) := by
  by_cases h128 : 128 ∣ w
  · have hcost : 1048576 * w ≤ W b :=
      ((Nat.mul_le_mul_right w (by decide : 1048576 ≤ (2 : ℕ) ^ 59)).trans hprice).trans
        ((extendedTriplingWeight_ge _).trans (hW.1 _))
    exact triplingLateClockEightEntry_cofactor hp hW.2.1 hwpos h128 hcost hbelow
  · have hnot128 : w % 128 ≠ 0 := fun he => h128 (Nat.dvd_of_mod_eq_zero he)
    have hcore : P (3 * w + 11) ↔ P (9 * w + 8) := by
      by_cases he : Even w
      · exact triplingLateClockPairedCharts_cofactor hp hW hwmod (Nat.even_iff.mp he) hnot128
          ((Nat.mul_le_mul_right w (by decide : (2 : ℕ) ^ 26 ≤ 2 ^ 59)).trans hprice) hbelow
      · exact triplingLateClockOffsetOdd hp hW hwmod (Nat.not_even_iff_odd.mp he)
          ((Nat.mul_le_mul_right w (by decide : (2 : ℕ) ^ 27 ≤ 2 ^ 59)).trans hprice) hbelow
    obtain ⟨hl, hr⟩ := pairedClockSteps w
    exact (pairedClockLabel hp (l := 1) hl).trans (hcore.trans (pairedClockLabel hp (l := 1) hr).symm)

/-- The affine paths and the paid positive entry exhaust
the clock-84 cofactors in each late profile. -/
theorem triplingAgreement_of_lateClockPaired {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 84 * v)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hD : D = 41 ∨ D = 42 := by
    rcases hprofile with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact h
  have hphase : D = d + 2 ∨ D = d + 3 := by
    rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hx
    rw [hx, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 84 * v by positivity)) hshape
  obtain ⟨w, hwpos, hwmod, hw⟩ := pairedClockCofactor (by omega) hv hshape
  have hprice := pairedClockPrice hprofile hshape hw
  have hland : shortcutStep^[84] u = 2 * w + 7 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    rw [pairedClockLanding hD hshape, hw]
    ring
  have hleft := (pairedClockLabel hp (shortcutFork_halvings d u)).trans (pairedClockLabel hp hland)
  have hright := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 84) hphase hshape
  rw [hw] at hright

  exact hleft.trans ((pairedClockLabels hp hW hwpos hwmod hprice hbelow).trans hright.symm)

#print axioms triplingAgreement_of_lateClockPaired

end CollatzConjecture
