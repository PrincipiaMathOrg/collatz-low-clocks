import Collatz.Community.Ledger.ShortcutBasics

/-!
# Aligned receiver meeting identity

For `D ≡ 10 (mod 144)`, the two arms `9 * D - 1` and `4 * D - 1`
meet after four and six shortcut steps respectively, at
`(243 * D + 2) / 16`.  Writing `D = 10 + 144 * u`, the common value
is `152 + 2187 * u`.  This is the generic helper-side meet
hypothesis of note n-da3d922ac8; the per-family affine premises
remain open.
-/

namespace CollatzConjecture.AlignedReceiverMeeting

private theorem step_89 (u : ℕ) :
    shortcutStep (89 + 1296 * u) = 134 + 1944 * u := by
  rw [shortcutStep_of_mod_two_eq_one (by omega)]
  omega

private theorem step_134 (u : ℕ) :
    shortcutStep (134 + 1944 * u) = 67 + 972 * u := by
  rw [shortcutStep_of_mod_two_eq_zero (by omega)]
  omega

private theorem step_67 (u : ℕ) :
    shortcutStep (67 + 972 * u) = 101 + 1458 * u := by
  rw [shortcutStep_of_mod_two_eq_one (by omega)]
  omega

private theorem step_101 (u : ℕ) :
    shortcutStep (101 + 1458 * u) = 152 + 2187 * u := by
  rw [shortcutStep_of_mod_two_eq_one (by omega)]
  omega

private theorem step_39 (u : ℕ) :
    shortcutStep (39 + 576 * u) = 59 + 864 * u := by
  rw [shortcutStep_of_mod_two_eq_one (by omega)]
  omega

private theorem step_59 (u : ℕ) :
    shortcutStep (59 + 864 * u) = 89 + 1296 * u := by
  rw [shortcutStep_of_mod_two_eq_one (by omega)]
  omega

/-- The parametrized common value. -/
theorem param_eq (u : ℕ) :
    (243 * (10 + 144 * u) + 2) / 16 = 152 + 2187 * u := by
  omega

/-- Four steps from `9 * D - 1` reach the common value. -/
theorem meeting_four {D : ℕ} (hD : 154 ≤ D) (hmod : D % 144 = 10) :
    shortcutStep^[4] (9 * D - 1) = (243 * D + 2) / 16 := by
  obtain ⟨u, hu⟩ : ∃ u, D = 10 + 144 * u := ⟨D / 144, by omega⟩
  subst hu
  rw [param_eq]
  have h1 : 9 * (10 + 144 * u) - 1 = 89 + 1296 * u := by omega
  rw [h1]
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id]
  rw [step_89, step_134, step_67, step_101]

/-- Six steps from `4 * D - 1` reach the common value. -/
theorem meeting_six {D : ℕ} (hD : 154 ≤ D) (hmod : D % 144 = 10) :
    shortcutStep^[6] (4 * D - 1) = (243 * D + 2) / 16 := by
  obtain ⟨u, hu⟩ : ∃ u, D = 10 + 144 * u := ⟨D / 144, by omega⟩
  subst hu
  rw [param_eq]
  have h1 : 4 * (10 + 144 * u) - 1 = 39 + 576 * u := by omega
  rw [h1]
  simp only [Function.iterate_succ, Function.comp_apply, Function.iterate_zero, id]
  rw [step_39, step_59, step_89, step_134, step_67, step_101]

/-- The numerator is divisible by `16`. -/
theorem dvd_sixteen {D : ℕ} (hmod : D % 144 = 10) :
    16 ∣ 243 * D + 2 := by
  obtain ⟨u, hu⟩ : ∃ u, D = 10 + 144 * u := ⟨D / 144, by omega⟩
  subst hu
  exact ⟨152 + 2187 * u, by ring⟩

/-- The meeting identity, all four parts together. -/
theorem meeting {D : ℕ} (hD : 154 ≤ D) (hmod : D % 144 = 10) :
    shortcutStep^[4] (9 * D - 1) = (243 * D + 2) / 16 ∧
    shortcutStep^[6] (4 * D - 1) = (243 * D + 2) / 16 ∧
    16 ∣ 243 * D + 2 :=
  ⟨meeting_four hD hmod, meeting_six hD hmod, dvd_sixteen hmod⟩

end CollatzConjecture.AlignedReceiverMeeting
