import Mathlib.Tactic

namespace OverlapSplit

/-- Overlap split arithmetic: for nonnegative shell, off, overlap
    with overlap ≤ min shell off, union = shell + off - overlap
    and union ≥ max shell off. -/
theorem union_eq (shell off overlap : ℚ)
    (h : overlap ≤ shell) (h2 : overlap ≤ off) :
    shell + off - overlap ≥ shell ∧ shell + off - overlap ≥ off := by
  constructor <;> linarith

theorem union_le_sum (shell off overlap : ℚ) (h : 0 ≤ overlap) :
    shell + off - overlap ≤ shell + off := by linarith

#print axioms union_eq

end OverlapSplit
