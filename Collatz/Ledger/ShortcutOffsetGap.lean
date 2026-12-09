import Collatz.Ledger.ShiftedRunAffine

/-! # A gap in normalized shifted offsets and an obstruction to sibling transport -/

namespace CollatzConjecture

open Function

private theorem shortcutShiftedCorrection_succ_tail (t x : ℕ) :
    shortcutShiftedCorrection (t + 1) x =
      if Even (shortcutStep^[t] x) then shortcutShiftedCorrection t x + 2 ^ t
      else 3 * shortcutShiftedCorrection t x := by
  rw [shortcutShiftedCorrection_add]
  by_cases h : Even (shortcutStep^[t] x)
  · simp [shortcutSlope, shortcutShiftedCorrection, h]
  · simp [shortcutSlope, shortcutShiftedCorrection, h]

/-- A normalized shifted offset is zero, exactly one half, or at least three quarters. -/
theorem shortcutShiftedCorrection_normalized_gap (t x : ℕ) :
    shortcutShiftedCorrection t x = 0 ∨
      2 * shortcutShiftedCorrection t x = 2 ^ t ∨
      3 * 2 ^ t ≤ 4 * shortcutShiftedCorrection t x := by
  induction t with
  | zero => exact .inl rfl
  | succ t ih =>
    rw [shortcutShiftedCorrection_succ_tail, pow_succ]
    rcases ih with h | h | h
    · split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega

/-- A normalized offset of one half means there is exactly one even input, at the end. -/
theorem shortcutShiftedCorrection_normalized_half_iff (t x : ℕ) :
    2 * shortcutShiftedCorrection (t + 1) x = 2 ^ (t + 1) ↔
      AllOddShortcutPrefix t x ∧ Even (shortcutStep^[t] x) := by
  have hpow : 0 < (2 : ℕ) ^ t := by positivity
  rw [shortcutShiftedCorrection_succ_tail, pow_succ]
  have hz : shortcutShiftedCorrection t x = 0 ↔ AllOddShortcutPrefix t x := by
    constructor
    · intro h j hj hEven
      have hp := (shortcutShiftedCorrection_pos_iff t x).mpr ⟨j, hj, hEven⟩
      omega
    · intro ho
      apply Nat.eq_zero_of_not_pos
      intro hp
      obtain ⟨j, hj, he⟩ := (shortcutShiftedCorrection_pos_iff t x).mp hp
      exact ho j hj he
  by_cases hEven : Even (shortcutStep^[t] x)
  · simp only [hEven, ite_true, and_true, ← hz]
    omega
  · simp only [hEven, ite_false, and_false]
    constructor
    · intro heq
      have hrel : 3 * shortcutShiftedCorrection t x = 2 ^ t := by omega
      rcases shortcutShiftedCorrection_normalized_gap t x with h | h | h <;> omega
    · intro hf
      exact hf.elim

/-- If appending the map `v ↦ 4^r * v + (4^r - 1)/3` removes the shifted
    constant of a shortcut window, it uses the first sibling and a window
    with one final even input. -/
theorem shortcutShiftedCorrection_homogeneous_sibling_only {t x r : ℕ}
    (hr : 0 < r)
    (h : (shortcutShiftedCorrection t x : ℚ) / 2 ^ t =
      (2 / 3 : ℚ) * (1 - ((4 : ℚ) ^ r)⁻¹)) :
    r = 1 ∧ ∃ j, t = j + 1 ∧ AllOddShortcutPrefix j x ∧ Even (shortcutStep^[j] x) := by
  have hp : (1 : ℚ) < 4 ^ r := one_lt_pow₀ (by norm_num) hr.ne'
  have hpp : (0 : ℚ) < 4 ^ r := by positivity
  have hi : (0 : ℚ) < ((4 : ℚ) ^ r)⁻¹ := inv_pos.mpr hpp
  have hil : ((4 : ℚ) ^ r)⁻¹ < 1 := by simpa using inv_lt_one_of_one_lt₀ hp
  have hpos : 0 < (shortcutShiftedCorrection t x : ℚ) / 2 ^ t := by
    rw [h]
    exact mul_pos (by norm_num) (sub_pos.mpr hil)
  have hlt : (shortcutShiftedCorrection t x : ℚ) / 2 ^ t < 3 / 4 := by rw [h]; linarith
  have hhalf : 2 * shortcutShiftedCorrection t x = 2 ^ t := by
    rcases shortcutShiftedCorrection_normalized_gap t x with hz | he | hge
    · simp [hz] at hpos
    · exact he
    · have hg : (3 : ℚ) * 2 ^ t ≤ 4 * (shortcutShiftedCorrection t x : ℚ) := by
        exact_mod_cast hge
      have h' : 3 / 4 ≤ (shortcutShiftedCorrection t x : ℚ) / 2 ^ t := by
        apply (le_div_iff₀ (by positivity)).mpr
        linarith
      exact (not_lt_of_ge h' hlt).elim
  have hrat : (shortcutShiftedCorrection t x : ℚ) / 2 ^ t = 1 / 2 := by
    apply (div_eq_iff (by positivity)).mpr
    have hh : (2 : ℚ) * (shortcutShiftedCorrection t x : ℚ) = 2 ^ t := by
      exact_mod_cast hhalf
    linarith
  have hv : ((4 : ℚ) ^ r)⁻¹ = 1 / 4 := by rw [hrat] at h; linarith
  have h4 : (4 : ℚ) ^ r = 4 := by
    have hm := congrArg (fun v : ℚ => (4 : ℚ) ^ r * v) hv
    change (4 : ℚ) ^ r * ((4 : ℚ) ^ r)⁻¹ = (4 : ℚ) ^ r * (1 / 4) at hm
    rw [mul_inv_cancel₀ hpp.ne'] at hm
    linarith
  have hr1 : r = 1 := by
    apply Nat.pow_right_injective (by decide : 2 ≤ (4 : ℕ))
    have hn : (4 : ℕ) ^ r = 4 := by exact_mod_cast h4
    simpa using hn
  have ht : t ≠ 0 := by
    intro hz
    simp [hz, shortcutShiftedCorrection] at hhalf
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
  exact ⟨hr1, j, rfl, (shortcutShiftedCorrection_normalized_half_iff j x).mp hhalf⟩

#print axioms shortcutShiftedCorrection_normalized_gap
#print axioms shortcutShiftedCorrection_normalized_half_iff
#print axioms shortcutShiftedCorrection_homogeneous_sibling_only

end CollatzConjecture
