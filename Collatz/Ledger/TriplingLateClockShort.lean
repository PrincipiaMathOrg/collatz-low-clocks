import Collatz.Ledger.TriplingLateClockShortCharts
import Collatz.Ledger.TriplingUpperHalvingProfiles

namespace CollatzConjecture

open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

private theorem shortLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {l x y : ℕ} (h : shortcutStep^[l] x = y) : P x ↔ P y := by
  subst y
  induction l with
  | zero => rfl
  | succ l ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem lateClockShort_landing {D u v : ℕ} (hD : D = 41 ∨ D = 42)
    (hshape : 3 ^ D * u = 1 + 2 ^ 88 * v) :
    3 * shortcutStep^[88] u = 1 + v := by
  obtain ⟨u₀, v₀, heq, hv₀, hland, hslope⟩ :
      ∃ u₀ v₀ : ℕ, 3 ^ D * u₀ = 1 + 2 ^ 88 * v₀ ∧ v₀ < 3 ^ D ∧
        3 * shortcutStep^[88] u₀ = 1 + v₀ ∧ 3 * shortcutSlope 88 u₀ = 3 ^ D := by
    rcases hD with rfl | rfl
    · exact ⟨76178053537675537769072971, 8977629877141577702, by decide, by decide, by decide, by decide⟩
    · exact ⟨231716024393455225072878361, 81923622631483150508, by decide, by decide, by decide, by decide⟩
  have hmod : Nat.ModEq (3 ^ D) (1 + 2 ^ 88 * v) (1 + 2 ^ 88 * v₀) := by
    rw [← hshape, ← heq]
    change (3 ^ D * u) % 3 ^ D = (3 ^ D * u₀) % 3 ^ D
    simp
  have hcop : Nat.Coprime (3 ^ D) (2 ^ 88) := ((by decide : Nat.Coprime 3 2).pow_left D).pow_right 88
  have hvmod := (Nat.ModEq.add_left_cancel' 1 hmod).cancel_left_of_coprime hcop
  change v % 3 ^ D = v₀ % 3 ^ D at hvmod
  rw [Nat.mod_eq_of_lt hv₀] at hvmod
  let k := v / 3 ^ D
  have hv : v = v₀ + 3 ^ D * k := by rw [← hvmod]; exact (Nat.mod_add_div v (3 ^ D)).symm
  have hu : u = u₀ + 2 ^ 88 * k := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ D)
    rw [mul_add, heq, hshape, hv]
    ring
  rw [hu, shortcutIterate_add_pow, hv, mul_add, ← mul_assoc, hland, hslope]
  ac_rfl

private theorem lateClockShort_cofactor {v : ℕ} (hv : Odd v) (hr : v % 2187 = 617) :
    ∃ w : ℕ, 0 < w ∧ w ≤ v ∧ v + 1 = 6 * w ∧ w % 729 = 103 := by
  let q := v / 2187
  have he : v = 617 + 2187 * q := by
    simpa [q, hr] using (Nat.mod_add_div v 2187).symm
  have hq : q % 2 = 0 := by
    have hp := Nat.odd_iff.mp hv
    have hm := Nat.mod_add_div q 2
    omega
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hq
  refine ⟨103 + 729 * k, by positivity, ?_, ?_, ?_⟩
  · rw [he, hk]
    omega
  · rw [he, hk]
    ring
  · simp

private theorem shortUpperStep {v w : ℕ} (hv : Odd v) (hw : v + 1 = 6 * w) :
    shortcutStep v = 9 * w - 1 := by
  rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hv)]
  omega

/-- The 88-shortcut normalization reduces all three late profiles to the same
cofactor comparison. The only extra lane beyond the finite affine chart is
the single unbounded class of multiples of 32. -/
theorem triplingAgreement_of_lateClockShortWith {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {d D u v : ℕ} (hprofile : (d = 38 ∧ D = 41) ∨ (d = 39 ∧ (D = 41 ∨ D = 42)))
    (hv : Odd v) (hshape : 3 ^ D * u = 1 + 2 ^ 88 * v)
    (hlane : ∀ w, 0 < w → 32 ∣ w → w % 9 = 4 → 2 ^ 35 * w ≤ 2 ^ d * u →
      (P w ↔ P (9 * w - 1)))
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  have hD : D = 41 ∨ D = 42 := by
    rcases hprofile with ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact h
  have hphase : D = d + 2 ∨ D = d + 3 := by
    rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
  have hdprice : 2 ^ 35 * 3 ^ D ≤ 2 ^ (d + 88) := by
    rcases hprofile with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro hx
    rw [hx, mul_zero] at hshape
    exact (Nat.ne_of_lt (show 0 < 1 + 2 ^ 88 * v by positivity)) hshape
  have h7 : 7 ≤ D := by rcases hD with rfl | rfl <;> decide
  have hdiv : (2187 : ℕ) ∣ 3 ^ D * u := (Nat.pow_dvd_pow 3 h7).trans (dvd_mul_right _ _)
  have hvmod₀ : Nat.ModEq 2187 (1 + 2 ^ 88 * v) (1 + 2 ^ 88 * 617) := by
    change (1 + 2 ^ 88 * v) % 2187 = (1 + 2 ^ 88 * 617) % 2187
    rw [← hshape, Nat.mod_eq_zero_of_dvd hdiv]
    decide
  have hvmod := (Nat.ModEq.add_left_cancel' 1 hvmod₀).cancel_left_of_coprime
    ((by decide : Nat.Coprime 2187 2).pow_right 88)
  change v % 2187 = 617 at hvmod
  obtain ⟨w, hwpos, hwv, hw, hwmod⟩ := lateClockShort_cofactor hv hvmod
  have hprice : 2 ^ 35 * w ≤ 2 ^ d * u := by
    have hbu : 3 ^ D * (2 ^ d * u) = 2 ^ d + 2 ^ (d + 88) * v := by
      rw [show 3 ^ D * (2 ^ d * u) = 2 ^ d * (3 ^ D * u) by ring, hshape, pow_add]
      ring
    have hh : 3 ^ D * (2 ^ 35 * w) ≤ 3 ^ D * (2 ^ d * u) := by
      rw [hbu, show 3 ^ D * (2 ^ 35 * w) = (2 ^ 35 * 3 ^ D) * w by ring]
      exact (Nat.mul_le_mul hdprice hwv).trans (Nat.le_add_left _ _)
    exact Nat.le_of_mul_le_mul_left hh (by positivity)
  have hl : shortcutStep^[88] u = 2 * w := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    rw [lateClockShort_landing hD hshape, add_comm 1, hw]
    ring
  have hr := shortUpperStep hv hw
  have hleft := (shortLabel hp (shortcutFork_halvings d u)).trans (shortLabel hp hl)
  have hright := (triplingUpperHalving_upperLabel hp hu (by decide : 2 ≤ 88) hphase hshape).trans
    (shortLabel hp (l := 1) hr)
  have hcore : P (2 * w) ↔ P (9 * w - 1) := by
    by_cases he : 32 ∣ w
    · have hw₉ : w % 9 = 4 := by
        rw [← Nat.mod_mod_of_dvd w (by decide : 9 ∣ 729), hwmod]
      have hhalving : P (2 * w) ↔ P w := by
        simpa only [pow_one, iterate_one] using (shortLabel hp (shortcutFork_halvings 1 w))
      exact hhalving.trans (hlane w hwpos he hw₉ hprice)
    · apply triplingLateClockShortCharts hp hW hwmod (fun hz => he (Nat.dvd_of_mod_eq_zero hz)) _ hbelow
      exact (Nat.mul_le_mul_right w (by decide : (2 : ℕ) ^ 32 ≤ 2 ^ 35)).trans hprice
  exact hleft.trans (hcore.trans hright.symm)

#print axioms triplingAgreement_of_lateClockShortWith

end CollatzConjecture
