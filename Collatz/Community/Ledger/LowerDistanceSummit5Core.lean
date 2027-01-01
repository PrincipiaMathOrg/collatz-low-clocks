import Mathlib.Tactic

-- LowerDistance staged slice (LowerDistanceSummit5Core); distinct interface forms,
-- hypotheses explicit. Concrete certificate/enumeration/
-- incidence/identification NOT established.
-- Collatz not proved; noDivergentOrbit/noNontrivialCycle open.

namespace CollatzConjecture.LowerDistanceSummit5Core

theorem count_arithmetic_5 :
    31 + 243 = 274 ∧ 31 % 13 = 5 ∧ 243 % 17 = 5 ∧
    31 * 243 = 7533 := by norm_num

theorem bound_form_5 {m n q : ℕ} (h : q ≤ m * n)
    (hm : m ≤ 31) (hn : n ≤ 243) : q ≤ 31 * 243 :=
  le_trans h (Nat.mul_le_mul hm hn)

theorem witness_form_5 {P : ℕ → Prop} {bound : ℕ}
    (h : ∃ i, i < bound ∧ P i) : ∃ i, P i := by
  rcases h with ⟨i, _, hi⟩; exact ⟨i, hi⟩

theorem exclusion_form_5 {P : Prop} (h : P → False) : ¬ P :=
  fun hp => h hp

theorem exhaustion_form_5 {P Q R : Prop}
    (h : P ∨ Q) (hP : P → R) (hQ : Q → R) : R := by
  rcases h with hp | hq
  · exact hP hp
  · exact hQ hq

end CollatzConjecture.LowerDistanceSummit5Core
