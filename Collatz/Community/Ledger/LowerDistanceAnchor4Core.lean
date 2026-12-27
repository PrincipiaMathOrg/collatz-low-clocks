import Mathlib.Tactic

-- LowerDistance staged slice (LowerDistanceAnchor4Core); distinct interface forms,
-- hypotheses explicit. Concrete certificate/enumeration/
-- incidence/identification NOT established.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.LowerDistanceAnchor4Core

theorem count_arithmetic_4 :
    31 + 243 = 274 ∧ 31 % 13 = 5 ∧ 243 % 17 = 5 ∧
    31 * 243 = 7533 := by norm_num

theorem collision_form_4 {s t u : ℚ} (hs : s ≠ 0)
    (h : s * t + 243 = s * u + 243) : t = u := by
  have h2 : s * t = s * u := by linarith
  exact mul_left_cancel₀ hs h2

theorem bound_form_4 {m n q : ℕ} (h : q ≤ m * n)
    (hm : m ≤ 31) (hn : n ≤ 243) : q ≤ 31 * 243 :=
  le_trans h (Nat.mul_le_mul hm hn)

theorem witness_form_4 {P : ℕ → Prop} {bound : ℕ}
    (h : ∃ i, i < bound ∧ P i) : ∃ i, P i := by
  rcases h with ⟨i, _, hi⟩; exact ⟨i, hi⟩

theorem exclusion_form_4 {P : Prop} (h : P → False) : ¬ P :=
  fun hp => h hp

end CollatzConjecture.LowerDistanceAnchor4Core
