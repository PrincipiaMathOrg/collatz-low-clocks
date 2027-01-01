import Mathlib

namespace CollatzConjecture.GraphModularAvoidCert

/-- Conditional core: GraphModularAvoid certificate class.
Row314GraphModularAvoid.safe, selector avoidance, Discounted
definition and fifthword.out residue list are explicit hypotheses;
this proves the assembly and exact arithmetic only. -/
theorem class_residue : 1728194194 % 2038431744 = 1728194194 := by
  norm_num

theorem sideways_complement : 384 - 299 = 85 := by norm_num

theorem bad_distinct : (1739 : ℕ) ≠ 2158 := by norm_num

theorem not_discounted_of_safe {safe discounted : Prop}
    (h : safe → ¬ discounted) (hs : safe) : ¬ discounted := h hs

theorem avoid_of_pick {pick : ℕ} {bad : ℕ → Prop}
    (h : pick ≠ 1739 ∧ pick ≠ 2158 → ¬ bad pick)
    (h1 : pick ≠ 1739) (h2 : pick ≠ 2158) : ¬ bad pick := h ⟨h1, h2⟩

end CollatzConjecture.GraphModularAvoidCert
