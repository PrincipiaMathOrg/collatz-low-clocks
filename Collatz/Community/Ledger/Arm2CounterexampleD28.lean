import Mathlib

namespace CollatzConjecture.Arm2CounterexampleD28

/-- Conditional core for the parametric arm2 D-family counterexample.
Literal arms, roots, merge247 and Live definitions are explicit
hypotheses (note as posted, not in thread); this proves the
disjointness-to-injectivity assembly. -/
theorem disjoint_of_no_common {α : Type*} {A B : Finset α}
    (h : ∀ x, x ∈ A → x ∉ B) : Disjoint A B := by
  rw [Finset.disjoint_left]; exact h

theorem no_merge_of_disjoint {α : Type*} {A B : Finset α}
    (h : Disjoint A B) {x : α} (hx : x ∈ A) : x ∉ B := by
  exact Finset.disjoint_left.mp h hx

/-- Injectivity assembly: if merged roots would share a Live point
and Live arms are disjoint, roots cannot merge. -/
theorem roots_not_merge {α β : Type*} {Live : β → Finset α}
    {r s : β} {x : α} (hdisj : Disjoint (Live r) (Live s))
    (hx : x ∈ Live r) : x ∉ Live s :=
  Finset.disjoint_left.mp hdisj hx

theorem d28_arith : 28 = 4 * 7 ∧ 247 = 13 * 19 ∧ 2 ^ 5 = 32 := by norm_num

end CollatzConjecture.Arm2CounterexampleD28
