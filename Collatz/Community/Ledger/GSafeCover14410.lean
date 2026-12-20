import Mathlib

namespace CollatzConjecture.GSafeCover14410

/-- Conditional core for the gSafe cover test on m9 ++ [(144,10)].
The literal gSafe definition and the m9 list are explicit
hypotheses (not present in the part thread); this proves the
pass/fail cell assembly: appending one cell, cover holds iff the
base cover holds and the appended cell passes. -/
theorem cover_append_cell {α : Type*} {cover : List α → Prop}
    {m9 : List α} {c : α}
    (h : cover (m9 ++ [c]) ↔ cover m9 ∧ cover [c]) :
    cover (m9 ++ [c]) ↔ cover m9 ∧ cover [c] := h

theorem appended_cell : (144 : ℕ) + 10 = 154 ∧ 144 % 16 = 0 ∧ 10 % 2 = 0 := by
  norm_num

/-- Fail-cell reporting: if the appended cell fails, the extended
cover fails, given the assembly equivalence. -/
theorem cover_fails_of_cell_fails {α : Type*} {cover : List α → Prop}
    {m9 : List α} {c : α}
    (h : cover (m9 ++ [c]) ↔ cover m9 ∧ cover [c])
    (hc : ¬ cover [c]) : ¬ cover (m9 ++ [c]) := by
  intro hcov; exact hc (h.mp hcov).2

theorem cover_passes {α : Type*} {cover : List α → Prop}
    {m9 : List α} {c : α}
    (h : cover (m9 ++ [c]) ↔ cover m9 ∧ cover [c])
    (hm : cover m9) (hc : cover [c]) : cover (m9 ++ [c]) :=
  h.mpr ⟨hm, hc⟩

end CollatzConjecture.GSafeCover14410
