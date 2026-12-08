import Collatz.Ledger.TriplingLateClockOneValuation
import Collatz.Ledger.TriplingLateClockPositiveTail
import Collatz.Ledger.TriplingUpperHalvingProfiles

namespace CollatzConjecture

open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem lateEarlierLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {l x y : ℕ} (h : shortcutStep^[l] x = y) : P x ↔ P y := by
  subst y
  induction l with
  | zero => rfl
  | succ l ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem lateEarlierLanding {D u v : ℕ} (hD : D = 41 ∨ D = 42)
    (hshape : 3 ^ D * u = 1 + 2 ^ 87 * v) :
    3 * shortcutStep^[87] u = 2 + v := by
  obtain ⟨u₀, v₀, heq, hv₀, hland, hslope⟩ :
      ∃ u₀ v₀ : ℕ, 3 ^ D * u₀ = 1 + 2 ^ 87 * v₀ ∧ v₀ < 3 ^ D ∧
        3 * shortcutStep^[87] u₀ = 2 + v₀ ∧ 3 * shortcutSlope 87 u₀ = 3 ^ D := by
    rcases hD with rfl | rfl
    · exact ⟨76178053537675537769072971, 17955259754283155404, by decide, by decide,
        by decide, by decide⟩
    · exact ⟨76973519482782690710487833, 54428256131453941807, by decide, by decide,
        by decide, by decide⟩
  have hmod : Nat.ModEq (3 ^ D) (1 + 2 ^ 87 * v) (1 + 2 ^ 87 * v₀) := by
    rw [← hshape, ← heq]
    change (3 ^ D * u) % 3 ^ D = (3 ^ D * u₀) % 3 ^ D
    simp
  have hcop : Nat.Coprime (3 ^ D) (2 ^ 87) := ((by decide : Nat.Coprime 3 2).pow_left D).pow_right 87
  have hvmod := (Nat.ModEq.add_left_cancel' 1 hmod).cancel_left_of_coprime hcop
  change v % 3 ^ D = v₀ % 3 ^ D at hvmod
  rw [Nat.mod_eq_of_lt hv₀] at hvmod
  let k := v / 3 ^ D
  have hv : v = v₀ + 3 ^ D * k := by rw [← hvmod]; exact (Nat.mod_add_div v (3 ^ D)).symm
  have hu : u = u₀ + 2 ^ 87 * k := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ D)
    rw [mul_add, heq, hshape, hv]
    ring
  rw [hu, shortcutIterate_add_pow, hv, mul_add, ← mul_assoc, hland, hslope]
  ac_rfl

private theorem lateEarlierCofactor {D u v : ℕ} (hD : 7 ≤ D) (hv : Odd v)
    (hshape : 3 ^ D * u = 1 + 2 ^ 87 * v) :
    ∃ w : ℕ, 0 < w ∧ w % 729 = 570 ∧ v = 6 * w + 1 := by
  have hdiv : (2187 : ℕ) ∣ 3 ^ D * u := (Nat.pow_dvd_pow 3 hD).trans (dvd_mul_right _ _)
  have hvmod₀ : Nat.ModEq 2187 (1 + 2 ^ 87 * v) (1 + 2 ^ 87 * 1234) := by
    change (1 + 2 ^ 87 * v) % 2187 = (1 + 2 ^ 87 * 1234) % 2187
    rw [← hshape, Nat.mod_eq_zero_of_dvd hdiv]
    decide
  have hvmod := (Nat.ModEq.add_left_cancel' 1 hvmod₀).cancel_left_of_coprime
    ((by decide : Nat.Coprime 2187 2).pow_right 87)
  change v % 2187 = 1234 at hvmod
  clear hvmod₀ hdiv hshape
  let j := v / 2187
  let k := j / 2
  have hj : v = 1234 + 2187 * j := by dsimp [j]; have := Nat.mod_add_div v 2187; omega
  have hp := Nat.odd_iff.mp hv
  have hjo : j % 2 = 1 := by omega
  have hjk : j = 2 * k + 1 := by dsimp [k]; omega
  refine ⟨570 + 729 * k, by omega, ?_, by omega⟩
  rw [Nat.add_mul_mod_self_left]

private theorem lateEarlierPrice {d D u v w : ℕ}
    (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hshape : 3 ^ D * u = 1 + 2 ^ 87 * v) (hw : v = 6 * w + 1) :
    2 ^ 62 * w ≤ 2 ^ d * u := by
  have hcoeff : 2 ^ 62 * 3 ^ D ≤ 6 * 2 ^ (d + 87) := by
    rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
  have hB : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 87) * v := by
    rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
    ring
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (3 : ℕ) ^ D)
  calc
    3 ^ D * (2 ^ 62 * w) = (2 ^ 62 * 3 ^ D) * w := by ring
    _ ≤ (6 * 2 ^ (d + 87)) * w := Nat.mul_le_mul_right w hcoeff
    _ = 2 ^ (d + 87) * (6 * w) := by ring
    _ ≤ 2 ^ (d + 87) * v := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 3 ^ D * (2 ^ d * u) := by rw [hB]; exact Nat.le_add_left _ _

private theorem lateEarlierOne {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hmod : w % 729 = 570) (hval : w % 4 = 2) (hprice : 2 ^ 62 * w ≤ b)
    (hbelow : TriplingAgreementBelowWith W P b) : P (1 + 2 * w) ↔ P (1 + 6 * w) := by
  let j := w / 729
  let p := 95 + 243 * (j / 2)
  have hw : w = 570 + 729 * j := by dsimp [j]; have := Nat.mod_add_div w 729; omega
  have hj : j % 2 = 0 := by omega
  have hwp : w = 6 * p := by dsimp [p]; omega
  have hpOdd : Odd p := Nat.odd_iff.mpr (by omega)
  have hpmod : p % 243 = 95 := by dsimp [p]; rw [Nat.add_mul_mod_self_left]
  have hcost : 2 ^ 31 * p ≤ b :=
    (Nat.mul_le_mul (by decide : (2 : ℕ) ^ 31 ≤ 2 ^ 62) (show p ≤ w by omega)).trans hprice
  have hc := triplingLateClock_ternaryAdjacencyOfResidue95 hp hW hpOdd hpmod hcost hbelow
  have hl := triplingRationalBridgePhase hp (n := 2) (E := 1) (i := 1) hpOdd (by decide)
  have hr := triplingRationalBridgePhase hp (n := 2) (E := 2) (i := 2) hpOdd (by decide)
  change P (1 + 2 ^ 2 * (3 ^ 1 * p)) ↔ P (3 * p) at hl
  change P (1 + 2 ^ 2 * (3 ^ 2 * p)) ↔ P (9 * p) at hr
  rw [show 2 ^ 2 * (3 ^ 1 * p) = 2 * w by rw [hwp]; ring] at hl
  rw [show 2 ^ 2 * (3 ^ 2 * p) = 6 * w by rw [hwp]; ring] at hr
  exact hl.trans (hc.trans hr.symm)

/-- Clock 87 has a shared normalization on the three late profiles.
The residual comparison has binary depth zero or two. -/
theorem triplingAgreement_of_lateClockEarlierWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 87 * v)
    (hlane : ∀ w, 0 < w → w % 729 = 570 → w % 8 ≠ 0 → w % 4 ≠ 2 → 2 ^ 62 * w ≤ 2 ^ d * u →
      (P (1 + 2 * w) ↔ P (1 + 6 * w)))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hD : D = 41 ∨ D = 42 := by
    rcases hprofile with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact h
  have hphase : D = d + 2 ∨ D = d + 3 := by
    rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
  have hu : 0 < u := by
    by_contra! hx
    rw [show u = 0 by omega, mul_zero] at hshape
    omega
  obtain ⟨w, hwpos, hwmod, hw⟩ := lateEarlierCofactor (by omega) hv hshape
  have hprice := lateEarlierPrice hprofile hshape hw
  have hl : shortcutStep^[87] u = 1 + 2 * w := by
    have := lateEarlierLanding hD hshape
    omega
  have hleft := (lateEarlierLabel hp (shortcutFork_halvings d u)).trans (lateEarlierLabel hp hl)
  have hright := triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 87) hphase hshape
  rw [hw, Nat.add_comm] at hright
  have hcore : P (1 + 2 * w) ↔ P (1 + 6 * w) := by
    by_cases h8 : w % 8 = 0
    · have hw3 : 3 ∣ w := by
        rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd w (by decide : 3 ∣ 729), hwmod]
      exact triplingLateClockPositiveTail_cofactor hp hW hwpos hw3 (Nat.dvd_of_mod_eq_zero h8)
        ((Nat.mul_le_mul_right w (by decide : (2 : ℕ) ^ 22 ≤ 2 ^ 62)).trans hprice) hbelow
    · by_cases h4 : w % 4 = 2
      · exact lateEarlierOne hp hW hwmod h4 hprice hbelow
      · exact hlane w hwpos hwmod h8 h4 hprice
  exact hleft.trans (hcore.trans hright.symm)

#print axioms triplingAgreement_of_lateClockEarlierWith

end CollatzConjecture
