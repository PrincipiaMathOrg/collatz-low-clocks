import Mathlib

/-!
# Actual e=0 tuple parity

Necessary-condition lemma for actual e=0 joins: combining the
actual-word congruence with the e=0 sibling tuple equation forces
`q = 0 ∨ m = 0`, with no positivity assumptions. This eliminates all
cases `q > 0` and `m > 0`; it does not itself prove StepOnS, and
neither open step is discharged.
-/

namespace CollatzConjecture.ActualE0TupleParity

theorem q_eq_zero_or_m_eq_zero {a m p q : ℕ} {B w t : ℤ}
    (h1 : (3 : ℤ) ^ a * w + B = t * (2 : ℤ) ^ p)
    (h2 : ((3 : ℤ) ^ a * w + B) * (2 : ℤ) ^ q
      = ((2 : ℤ) ^ m * w - 1) * (2 : ℤ) ^ p) :
    q = 0 ∨ m = 0 := by
  have key : t * (2 : ℤ) ^ q = (2 : ℤ) ^ m * w - 1 := by
    apply mul_right_cancel₀ (b := (2 : ℤ) ^ p)
      (pow_ne_zero p (by norm_num : (2 : ℤ) ≠ 0))
    rw [h1] at h2
    linear_combination h2
  by_cases hq : q = 0
  · exact Or.inl hq
  by_cases hm : m = 0
  · exact Or.inr hm
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  rw [pow_succ, pow_succ] at key
  have hcontra : 2 * (t * (2 : ℤ) ^ q' - (2 : ℤ) ^ m' * w) = -1 := by
    linear_combination key
  omega

end CollatzConjecture.ActualE0TupleParity
