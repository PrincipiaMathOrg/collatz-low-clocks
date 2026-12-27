import Mathlib.Tactic

-- TritScreen staged slice (TritScreenAnchor4Core); distinct interface forms,
-- hypotheses explicit. Concrete certificate/enumeration/
-- incidence/identification NOT established.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.TritScreenAnchor4Core

theorem count_arithmetic_4 :
    729 + 512 = 1241 ∧ 729 % 13 = 1 ∧ 512 % 17 = 2 ∧
    729 * 512 = 373248 := by norm_num

theorem collision_form_4 {s t u : ℚ} (hs : s ≠ 0)
    (h : s * t + 512 = s * u + 512) : t = u := by
  have h2 : s * t = s * u := by linarith
  exact mul_left_cancel₀ hs h2

theorem bound_form_4 {m n q : ℕ} (h : q ≤ m * n)
    (hm : m ≤ 729) (hn : n ≤ 512) : q ≤ 729 * 512 :=
  le_trans h (Nat.mul_le_mul hm hn)

theorem witness_form_4 {P : ℕ → Prop} {bound : ℕ}
    (h : ∃ i, i < bound ∧ P i) : ∃ i, P i := by
  rcases h with ⟨i, _, hi⟩; exact ⟨i, hi⟩

theorem exclusion_form_4 {P : Prop} (h : P → False) : ¬ P :=
  fun hp => h hp

end CollatzConjecture.TritScreenAnchor4Core
