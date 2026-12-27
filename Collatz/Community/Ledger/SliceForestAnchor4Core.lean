import Mathlib.Tactic

-- SliceForest staged slice (SliceForestAnchor4Core); distinct interface forms,
-- hypotheses explicit. Concrete certificate/enumeration/
-- incidence/identification NOT established.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.SliceForestAnchor4Core

theorem count_arithmetic_4 :
    1024 + 729 = 1753 ∧ 1024 % 13 = 10 ∧ 729 % 17 = 15 ∧
    1024 * 729 = 746496 := by norm_num

theorem collision_form_4 {s t u : ℚ} (hs : s ≠ 0)
    (h : s * t + 729 = s * u + 729) : t = u := by
  have h2 : s * t = s * u := by linarith
  exact mul_left_cancel₀ hs h2

theorem bound_form_4 {m n q : ℕ} (h : q ≤ m * n)
    (hm : m ≤ 1024) (hn : n ≤ 729) : q ≤ 1024 * 729 :=
  le_trans h (Nat.mul_le_mul hm hn)

theorem witness_form_4 {P : ℕ → Prop} {bound : ℕ}
    (h : ∃ i, i < bound ∧ P i) : ∃ i, P i := by
  rcases h with ⟨i, _, hi⟩; exact ⟨i, hi⟩

theorem exclusion_form_4 {P : Prop} (h : P → False) : ¬ P :=
  fun hp => h hp

end CollatzConjecture.SliceForestAnchor4Core
