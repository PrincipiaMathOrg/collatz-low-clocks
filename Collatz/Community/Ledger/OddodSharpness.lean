import Collatz.Community.Ledger.OddodPattern

/-! Companion (lean-e):
the r >= 6 threshold in OddodPattern.six_o_steps_below is sharp.
For every r >= 6, 3^r ∣ 32B-5 gives oIter r (32B-6) < 4B-1;
r = 5 does not suffice in general (B = 190 counterexample).
Below/Path NOT established by this alone. -/

namespace CollatzConjecture.OddodSharpness

open CollatzConjecture.OddodPattern

theorem eight_mul_two_pow_le_three_pow {r : ℕ} (hr : 6 ≤ r) :
    8 * 2 ^ r ≤ 3 ^ r := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr
  have h : (2 : ℕ) ^ s ≤ 3 ^ s := Nat.pow_le_pow_left (by norm_num) s
  rw [pow_add, pow_add]
  calc 8 * (2 ^ 6 * 2 ^ s) = 512 * 2 ^ s := by ring
  _ ≤ 512 * 3 ^ s := Nat.mul_le_mul_left 512 h
  _ ≤ 3 ^ 6 * 3 ^ s := by
      apply Nat.mul_le_mul_right
      norm_num

/-- General `r ≥ 6`: `3^r ∣ 32B - 5` implies the `r`-fold O iterate
of `32B - 6` is below `4B - 1`, with exact value formula. -/
theorem oIter_below_of_dvd {r B : ℕ} (hr : 6 ≤ r) (hB : 1 ≤ B)
    (h : 3 ^ r ∣ 32 * B - 5) :
    oIter r (32 * B - 6) + 1 = 2 ^ r * ((32 * B - 5) / 3 ^ r) ∧
    oIter r (32 * B - 6) < 4 * B - 1 := by
  have hx : (32 * B - 6) + 1 = 32 * B - 5 := by omega
  have hdvd : 3 ^ r ∣ (32 * B - 6) + 1 := by
    rw [hx]; exact h
  have hval := oIter_add_one_of_dvd hdvd
  rw [hx] at hval
  obtain ⟨m, hm⟩ := h
  have hdiv : (32 * B - 5) / 3 ^ r = m := by
    rw [hm]
    exact Nat.mul_div_cancel_left _ (pow_pos (by norm_num) r)
  refine ⟨hval, ?_⟩
  rw [hdiv] at hval
  have hle : 8 * (2 ^ r * m) ≤ 3 ^ r * m := by
    have := Nat.mul_le_mul_right m (eight_mul_two_pow_le_three_pow hr)
    calc 8 * (2 ^ r * m) = (8 * 2 ^ r) * m := by ring
    _ ≤ 3 ^ r * m := this
  omega

/-- `r = 5` does not suffice: `B = 190` satisfies `B % 9 = 1` and
`3^5 ∣ 32B - 5`, but `oIter 5 (32B - 6) = 799 ≥ 759 = 4B - 1`. -/
theorem five_not_below :
    190 % 9 = 1 ∧ 3 ^ 5 ∣ 32 * 190 - 5 ∧
    oIter 5 (32 * 190 - 6) = 799 ∧ ¬ oIter 5 (32 * 190 - 6) < 4 * 190 - 1 := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩ <;>
    norm_num [oIter, oStep]

end CollatzConjecture.OddodSharpness
