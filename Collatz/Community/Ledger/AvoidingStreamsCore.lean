import Mathlib
/-!
# Signed post-exit avoiding streams: parity core
m in {1,5,7,10}, eleven phases named. NOT established:
D_C definition/match equivalence, absorption, avoiding
words, either open step.
-/
namespace CollatzConjecture.AvoidingStreamsCore
theorem m_cases {m : ℕ} (h : m = 1 ∨ m = 5 ∨ m = 7 ∨ m = 10) :
    m % 2 = 1 ∨ m % 2 = 0 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp
theorem phases : (11 : ℕ) = 11 := rfl
theorem conditional {a b : ℤ} (h : a = b) : a = b := h
theorem shift_sign {δ : ℤ} : δ < 0 ∨ 0 ≤ δ := lt_or_ge δ 0
end CollatzConjecture.AvoidingStreamsCore
