import Collatz.Ledger.TriplingLateClockMixedTail
import Collatz.Ledger.TriplingLateClockMixedBands
import Collatz.Ledger.TriplingUpperHalvingProfiles

namespace CollatzConjecture

open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem mixedClockLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {l x y : ℕ} (h : shortcutStep^[l] x = y) : P x ↔ P y := by
  subst y
  induction l with
  | zero => rfl
  | succ l ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem mixedClockLanding {D u v : ℕ} (hD : D = 41 ∨ D = 42)
    (hshape : 3 ^ D * u = 1 + 2 ^ 86 * v) :
    3 * shortcutStep^[86] u = 4 + v := by
  obtain ⟨u₀, v₀, heq, hv₀, hland, hslope⟩ :
      ∃ u₀ v₀ : ℕ, 3 ^ D * u₀ = 1 + 2 ^ 86 * v₀ ∧ v₀ < 3 ^ D ∧
        3 * shortcutStep^[86] u₀ = 4 + v₀ ∧ 3 * shortcutSlope 86 u₀ = 3 ^ D := by
    rcases hD with rfl | rfl
    · exact ⟨76178053537675537769072971, 35910519508566310808, by decide, by decide,
        by decide, by decide⟩
    · exact ⟨76973519482782690710487833, 108856512262907883614, by decide, by decide,
        by decide, by decide⟩
  have hmod : Nat.ModEq (3 ^ D) (1 + 2 ^ 86 * v) (1 + 2 ^ 86 * v₀) := by
    rw [← hshape, ← heq]
    change (3 ^ D * u) % 3 ^ D = (3 ^ D * u₀) % 3 ^ D
    simp
  have hcop : Nat.Coprime (3 ^ D) (2 ^ 86) := ((by decide : Nat.Coprime 3 2).pow_left D).pow_right 86
  have hvmod := (Nat.ModEq.add_left_cancel' 1 hmod).cancel_left_of_coprime hcop
  change v % 3 ^ D = v₀ % 3 ^ D at hvmod
  rw [Nat.mod_eq_of_lt hv₀] at hvmod
  let k := v / 3 ^ D
  have hv : v = v₀ + 3 ^ D * k := by rw [← hvmod]; exact (Nat.mod_add_div v (3 ^ D)).symm
  have hu : u = u₀ + 2 ^ 86 * k := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ D)
    rw [mul_add, heq, hshape, hv]
    ring
  rw [hu, shortcutIterate_add_pow, hv, mul_add, ← mul_assoc, hland, hslope]
  ac_rfl

private theorem mixedClockCofactor {D u v : ℕ} (hD : 7 ≤ D) (hv : Odd v)
    (hshape : 3 ^ D * u = 1 + 2 ^ 86 * v) :
    ∃ w : ℕ, 0 < w ∧ w % 729 = 46 ∧ v = 6 * w + 5 := by
  have hdiv : (2187 : ℕ) ∣ 3 ^ D * u := (Nat.pow_dvd_pow 3 hD).trans (dvd_mul_right _ _)
  have hvmod₀ : Nat.ModEq 2187 (1 + 2 ^ 86 * v) (1 + 2 ^ 86 * 281) := by
    change (1 + 2 ^ 86 * v) % 2187 = (1 + 2 ^ 86 * 281) % 2187
    rw [← hshape, Nat.mod_eq_zero_of_dvd hdiv]
    decide
  have hvmod := (Nat.ModEq.add_left_cancel' 1 hvmod₀).cancel_left_of_coprime
    ((by decide : Nat.Coprime 2187 2).pow_right 86)
  change v % 2187 = 281 at hvmod
  clear hvmod₀ hdiv hshape
  let j := v / 2187
  let k := j / 2
  have hj : v = 281 + 2187 * j := by dsimp [j]; have := Nat.mod_add_div v 2187; omega
  have hp := Nat.odd_iff.mp hv
  have hje : j % 2 = 0 := by omega
  have hjk : j = 2 * k := by dsimp [k]; omega
  refine ⟨46 + 729 * k, by omega, ?_, by omega⟩
  rw [Nat.add_mul_mod_self_left]

private theorem mixedClockPrice {d D u v w : ℕ}
    (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hshape : 3 ^ D * u = 1 + 2 ^ 86 * v) (hw : v = 6 * w + 5) :
    2 ^ 61 * w ≤ 2 ^ d * u := by
  have hcoeff : 2 ^ 61 * 3 ^ D ≤ 6 * 2 ^ (d + 86) := by
    rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
  have hB : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 86) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  calc
    3 ^ D * (2 ^ 61 * w) = (2 ^ 61 * 3 ^ D) * w := by ring
    _ ≤ (6 * 2 ^ (d + 86)) * w := Nat.mul_le_mul_right w hcoeff
    _ = 2 ^ (d + 86) * (6 * w) := by ring
    _ ≤ 2 ^ (d + 86) * v := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 3 ^ D * (2 ^ d * u) := by rw [hB]; exact Nat.le_add_left _ _

private theorem mixedClockSteps (w : ℕ) :
    shortcutStep (2 * w + 3) = 3 * w + 5 ∧ shortcutStep (6 * w + 5) = 9 * w + 8 := by
  have hl : Odd (2 * w + 3) := Nat.odd_iff.mpr (by omega)
  have hr : Odd (6 * w + 5) := Nat.odd_iff.mpr (by omega)
  simp only [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hl),
    ite_eq_right (Nat.not_even_iff_odd.mpr hr)]
  omega

private theorem mixedClockLabels {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hwpos : 0 < w) (hwmod : w % 729 = 46) (hprice : 2 ^ 61 * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) :
    P (2 * w + 3) ↔ P (6 * w + 5) := by
  by_cases h64 : 64 ∣ w
  · have hcost : 1048576 * w ≤ W b :=
      ((Nat.mul_le_mul_right w (by decide : 1048576 ≤ (2 : ℕ) ^ 61)).trans hprice).trans
        ((extendedTriplingWeight_ge _).trans (hW.1 _))
    exact triplingLateClockMixedTail_cofactor hp hW.2.1 hwpos h64 hcost hbelow
  · have hcost : 2 ^ 28 * w ≤ b :=
      (Nat.mul_le_mul_right w (by decide : (2 : ℕ) ^ 28 ≤ 2 ^ 61)).trans hprice
    have hcore := triplingLateClockMixedBands_cofactor hp hW hwmod
      (fun he => h64 (Nat.dvd_of_mod_eq_zero he)) hcost hbelow
    obtain ⟨hl, hr⟩ := mixedClockSteps w
    exact (mixedClockLabel hp (l := 1) hl).trans (hcore.trans (mixedClockLabel hp (l := 1) hr).symm)

/-- The six affine paths and the unbounded mixed positive tail exhaust
the clock-86 cofactors in each late profile. -/
theorem triplingAgreement_of_lateClockMixed {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 86 * v)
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
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 86 * v by positivity)) hshape
  obtain ⟨w, hwpos, hwmod, hw⟩ := mixedClockCofactor (by omega) hv hshape
  have hprice := mixedClockPrice hprofile hshape hw
  have hland : shortcutStep^[86] u = 2 * w + 3 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    rw [mixedClockLanding hD hshape, hw]
    ring
  have hleft := (mixedClockLabel hp (shortcutFork_halvings d u)).trans (mixedClockLabel hp hland)
  have hright := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 86) hphase hshape
  rw [hw] at hright

  exact hleft.trans ((mixedClockLabels hp hW hwpos hwmod hprice hbelow).trans hright.symm)

#print axioms triplingAgreement_of_lateClockMixed

end CollatzConjecture
