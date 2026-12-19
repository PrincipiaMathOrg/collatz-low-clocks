import Mathlib

namespace CollatzConjecture.TertiaryMissClass

/-- Conditional core for the tertiary miss class, m = 2..10.
The receiver projection, signed trajectory, contact and tail notions
are not defined in the part/thread, so trajectory/contact facts are
explicit hypotheses. What is proved exactly: the projection values
-1 + 3^(-m) are nonzero and lie in (-1, 0) for m = 2..10 (indeed for
every m >= 1), the denominators 3^m for m = 2..10, and the density
identity 2^(-(L-1)) = 2 / 2^L. Density alone does not prove contact
or its absence; that link stays an input. -/
theorem projection_mem {m : ℕ} (hm : 1 ≤ m) :
    (-1 : ℚ) < -1 + (3 : ℚ) ^ (-(m : ℤ)) ∧ -1 + (3 : ℚ) ^ (-(m : ℤ)) < 0 := by
  have h1 : (0 : ℚ) < (3 : ℚ) ^ (-(m : ℤ)) := by positivity
  have h2 : (3 : ℚ) ^ (-(m : ℤ)) ≤ 1 / 3 := by
    rw [zpow_neg, zpow_natCast, one_div]
    apply inv_anti₀ (by norm_num)
    calc (3 : ℚ) = 3 ^ 1 := by norm_num
    _ ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) hm
  constructor <;> linarith

theorem projection_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    -1 + (3 : ℚ) ^ (-(m : ℤ)) ≠ 0 :=
  ne_of_lt (projection_mem hm).2

theorem denominators_2_to_10 :
    3 ^ 2 = 9 ∧ 3 ^ 3 = 27 ∧ 3 ^ 4 = 81 ∧ 3 ^ 5 = 243 ∧ 3 ^ 6 = 729 ∧
    3 ^ 7 = 2187 ∧ 3 ^ 8 = 6561 ∧ 3 ^ 9 = 19683 ∧ 3 ^ 10 = 59049 := by
  norm_num

theorem density_identity {L : ℕ} (hL : 1 ≤ L) :
    (2 : ℚ) ^ (-((L : ℤ) - 1)) = 2 / 2 ^ L := by
  rw [show (-((L : ℤ) - 1)) = 1 - (L : ℤ) by ring,
    zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one, zpow_natCast]

theorem miss_of_trajectory {m : ℕ} {Contact : ℚ → Prop}
    (hm : 2 ≤ m ∧ m ≤ 10)
    (h : ∀ x : ℚ, -1 < x → x < 0 → ¬ Contact x) :
    ¬ Contact (-1 + (3 : ℚ) ^ (-(m : ℤ))) :=
  h _ (projection_mem (by omega)).1 (projection_mem (by omega)).2

end CollatzConjecture.TertiaryMissClass
