import Collatz.Ledger.BeforeLowInverseMass
import Collatz.Ledger.SyracuseSiblingRepair

/-!
# Preserving the before-low guard under sibling repair

The two extra halvings on the repaired path introduce only even states.
The repaired start is higher, and the paths agree after the two-clock
shift. The shortcut odd count stays the same.
-/

namespace CollatzConjecture

open Function

private theorem odd_repaired_start (u : ℕ) : Odd (4 * u + 1) := by
  rw [Nat.odd_iff]
  omega

private theorem both_steps_halve_double (m : ℕ) :
    collatzStep (2 * m) = m ∧ shortcutStep (2 * m) = m := by
  have he : Even (2 * m) := ⟨m, by omega⟩
  have hd : (2 * m) / 2 = m := by omega
  simp only [collatzStep, shortcutStep, ite_eq_left he, hd, and_self]

/-- The ordinary repaired path reaches the first ordinary iterate of the
original path at clock three. The two positive intermediate states are even. -/
theorem collatz_sibling_repair_coalesces {u : ℕ} (hu : Odd u) :
    collatzStep^[3] (4 * u + 1) = collatzStep u ∧
      ∀ i, 0 < i → i < 3 → Even (collatzStep^[i] (4 * u + 1)) := by
  have h₁ : collatzStep (4 * u + 1) = 2 * (2 * collatzStep u) := by
    simp only [collatzStep, ite_eq_right (Nat.not_even_iff_odd.mpr hu),
      ite_eq_right (Nat.not_even_iff_odd.mpr (odd_repaired_start u))]
    omega
  have h₂ : collatzStep^[2] (4 * u + 1) = 2 * collatzStep u := by
    change collatzStep (collatzStep (4 * u + 1)) = _
    rw [h₁, (both_steps_halve_double _).1]
  have h₃ : collatzStep^[3] (4 * u + 1) = collatzStep u := by
    change collatzStep (collatzStep^[2] (4 * u + 1)) = _
    rw [h₂, (both_steps_halve_double _).1]
  refine ⟨h₃, ?_⟩
  intro i hi hil
  have hcases : i = 1 ∨ i = 2 := by omega
  rcases hcases with rfl | rfl
  · change Even (collatzStep (4 * u + 1))
    rw [h₁]
    exact ⟨2 * collatzStep u, by omega⟩
  · rw [h₂]
    exact ⟨collatzStep u, by omega⟩

/-- Each positive ordinary clock is shifted by exactly two. -/
theorem collatzIterate_four_mul_add_one_add_two {u t : ℕ} (hu : Odd u) (ht : 0 < t) :
    collatzStep^[t + 2] (4 * u + 1) = collatzStep^[t] u := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  rw [show j.succ + 2 = j + 3 by omega, iterate_add_apply,
    (collatz_sibling_repair_coalesces hu).1, iterate_succ_apply]

/-- An actual positive-clock hit preserves the guard. The extra states
need only be even, because the guard concerns low odd states. -/
theorem reachesTargetBeforeLow_four_mul_add_one_of_pos {R z u t : ℕ}
    (hu : Odd u) (hR : R < u) (ht : 0 < t) (hfinish : collatzStep^[t] u = z)
    (hguard : ∀ j ≤ t, ¬ (collatzStep^[j] u ≤ R ∧ Odd (collatzStep^[j] u))) :
    reachesTargetBeforeLow R z (4 * u + 1) := by
  refine ⟨t + 2, (collatzIterate_four_mul_add_one_add_two hu ht).trans hfinish, ?_⟩
  intro j hj hbad
  by_cases hj₀ : j = 0
  · subst j
    have hle : 4 * u + 1 ≤ R := by simpa only [iterate_zero_apply] using hbad.1
    omega
  by_cases hj₃ : j < 3
  · exact (Nat.not_even_iff_odd.mpr hbad.2)
      ((collatz_sibling_repair_coalesces hu).2 j (Nat.pos_of_ne_zero hj₀) hj₃)
  · have hsame : collatzStep^[j] (4 * u + 1) = collatzStep^[j - 2] u := by
      simpa only [show j - 2 + 2 = j by omega] using
        collatzIterate_four_mul_add_one_add_two hu (t := j - 2) (by omega)
    exact hguard (j - 2) (by omega) (hsame ▸ hbad)

/-- When the target differs from the start, any before-low hit has a
positive clock and therefore transfers to the repaired path. -/
theorem reachesTargetBeforeLow_four_mul_add_one {R z u : ℕ}
    (hu : Odd u) (hR : R < u) (hzu : z ≠ u) (hpath : reachesTargetBeforeLow R z u) :
    reachesTargetBeforeLow R z (4 * u + 1) := by
  obtain ⟨t, ht, hguard⟩ := hpath
  have hpos : 0 < t := by
    by_contra! hn
    have hzero : t = 0 := by omega
    exact hzu (by simpa only [hzero, iterate_zero_apply] using ht.symm)
  exact reachesTargetBeforeLow_four_mul_add_one_of_pos hu hR hpos ht hguard

private theorem twice_shortcutStep_of_odd {n : ℕ} (hn : Odd n) :
    2 * shortcutStep n = 3 * n + 1 := by
  have hmod := Nat.odd_iff.mp hn
  simp only [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hn)]
  omega

/-- The repaired shortcut paths also differ by exactly two clocks and
have the same odd count at the shifted endpoint. -/
theorem shortcut_sibling_repair_clock_and_oddCount {u t : ℕ} (hu : Odd u) (ht : 0 < t) :
    shortcutStep^[t + 2] (4 * u + 1) = shortcutStep^[t] u ∧
      shortcutOddCount (t + 2) (4 * u + 1) = shortcutOddCount t u := by
  have hv := odd_repaired_start u
  have h₁ : shortcutStep (4 * u + 1) = 2 * (2 * shortcutStep u) := by
    have huStep := twice_shortcutStep_of_odd hu
    have hvStep := twice_shortcutStep_of_odd hv
    omega
  have h₂ : shortcutStep^[2] (4 * u + 1) = 2 * shortcutStep u := by
    change shortcutStep (shortcutStep (4 * u + 1)) = _
    rw [h₁, (both_steps_halve_double _).2]
  have h₃ : shortcutStep^[3] (4 * u + 1) = shortcutStep u := by
    change shortcutStep (shortcutStep^[2] (4 * u + 1)) = _
    rw [h₂, (both_steps_halve_double _).2]
  have he₁ : Even (shortcutStep (4 * u + 1)) := by
    rw [h₁]
    exact ⟨2 * shortcutStep u, by omega⟩
  have he₂ : Even (shortcutStep (shortcutStep (4 * u + 1))) := by
    change Even (shortcutStep^[2] (4 * u + 1))
    rw [h₂]
    exact ⟨shortcutStep u, by omega⟩
  have hc : shortcutOddCount 3 (4 * u + 1) = 1 := by
    simp [shortcutOddCount, Nat.not_even_iff_odd.mpr hv, he₁, he₂]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  constructor
  · rw [show j.succ + 2 = j + 3 by omega, iterate_add_apply, h₃, iterate_succ_apply]
  · rw [show j.succ + 2 = 3 + j by omega, shortcutOddCount_add, hc, h₃]
    simp [shortcutOddCount, Nat.not_even_iff_odd.mpr hu, Nat.add_comm]

end CollatzConjecture
