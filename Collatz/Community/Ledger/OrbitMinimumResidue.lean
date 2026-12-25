import Mathlib
import Collatz.Community.Ledger.DyadicLiftTowerCore

/-! # Residues of an orbit minimum

The two-branch steer (n-a3364890cb) uses a minimum `m > 1` with `T^i m ≥ m` for the first
shortcut steps.  Five steps already pin `m mod 32`: an even `m` drops at step 1, `m ≡ 1 (4)` at
step 2, `m ≡ 3 (16)` at step 4, and `m ≡ 11, 23 (32)` at step 5.  So
`m ≡ 7, 15, 27` or `31 (mod 32)`. -/

namespace CollatzConjecture.OrbitMinimumResidue


open CollatzConjecture DyadicLiftTowerCore

theorem drop_even (m : ℕ) (h : m % 2 = 0) (hm : 1 < m) : shortcutStep^[1] m < m := by
  simp only [Function.iterate_one]; rw [step_even h]; omega

theorem drop_one_mod_four (m : ℕ) (h : m % 4 = 1) (hm : 1 < m) : shortcutStep^[2] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k + 1 := ⟨m / 4, by omega⟩
  have a1 : shortcutStep (4 * k + 1) = 6 * k + 2 := by rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (6 * k + 2) = 3 * k + 1 := by rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a1, a2]; omega

theorem drop_three_mod_sixteen (m : ℕ) (h : m % 16 = 3) : shortcutStep^[4] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 16 * k + 3 := ⟨m / 16, by omega⟩
  have a1 : shortcutStep (16 * k + 3) = 24 * k + 5 := by rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (24 * k + 5) = 36 * k + 8 := by rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (36 * k + 8) = 18 * k + 4 := by rw [step_even (by omega)]; omega
  have a4 : shortcutStep (18 * k + 4) = 9 * k + 2 := by rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a1, a2, a3, a4]; omega

theorem drop_eleven_mod_32 (m : ℕ) (h : m % 32 = 11) : shortcutStep^[5] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 32 * k + 11 := ⟨m / 32, by omega⟩
  have a1 : shortcutStep (32 * k + 11) = 48 * k + 17 := by rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (48 * k + 17) = 72 * k + 26 := by rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (72 * k + 26) = 36 * k + 13 := by rw [step_even (by omega)]; omega
  have a4 : shortcutStep (36 * k + 13) = 54 * k + 20 := by rw [step_odd (by omega)]; omega
  have a5 : shortcutStep (54 * k + 20) = 27 * k + 10 := by rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a1, a2, a3, a4, a5]; omega

theorem drop_23_mod_32 (m : ℕ) (h : m % 32 = 23) : shortcutStep^[5] m < m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 32 * k + 23 := ⟨m / 32, by omega⟩
  have a1 : shortcutStep (32 * k + 23) = 48 * k + 35 := by rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (48 * k + 35) = 72 * k + 53 := by rw [step_odd (by omega)]; omega
  have a3 : shortcutStep (72 * k + 53) = 108 * k + 80 := by rw [step_odd (by omega)]; omega
  have a4 : shortcutStep (108 * k + 80) = 54 * k + 40 := by rw [step_even (by omega)]; omega
  have a5 : shortcutStep (54 * k + 40) = 27 * k + 20 := by rw [step_even (by omega)]; omega
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
  rw [a1, a2, a3, a4, a5]; omega

/-- **Minimum residues.** If `m > 1` and `T^i m ≥ m` for `i ≤ 5`, then
`m ≡ 7, 15, 27` or `31 (mod 32)`. -/
theorem mod_32 (m : ℕ) (hm : 1 < m) (hmin : ∀ i ≤ 5, m ≤ shortcutStep^[i] m) :
    m % 32 = 7 ∨ m % 32 = 15 ∨ m % 32 = 27 ∨ m % 32 = 31 := by
  by_contra hne
  rcases Nat.mod_two_eq_zero_or_one m with h2 | h2
  · exact absurd (hmin 1 (by norm_num)) (not_le.mpr (drop_even m h2 hm))
  by_cases h4 : m % 4 = 1
  · exact absurd (hmin 2 (by norm_num)) (not_le.mpr (drop_one_mod_four m h4 hm))
  by_cases h16 : m % 16 = 3
  · exact absurd (hmin 4 (by norm_num)) (not_le.mpr (drop_three_mod_sixteen m h16))
  by_cases h11 : m % 32 = 11
  · exact absurd (hmin 5 le_rfl) (not_le.mpr (drop_eleven_mod_32 m h11))
  have h23 : m % 32 = 23 := by omega
  exact absurd (hmin 5 le_rfl) (not_le.mpr (drop_23_mod_32 m h23))

end CollatzConjecture.OrbitMinimumResidue
