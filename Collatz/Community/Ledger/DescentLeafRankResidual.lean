import Mathlib

namespace CollatzConjecture.DescentLeafRankResidual

/-- Descent leaf rank residual core: a descent leaf has rank strictly
below its parent (explicit hypothesis). Identifying dyadic
survivor/leaf rank is unproved. -/
theorem descent_leaf_below {α : Type*} {rank : α → ℕ} {leaf parent : α}
    (h : rank leaf < rank parent) :
    rank leaf < rank parent := h

theorem descent_leaf_ne {α : Type*} {rank : α → ℕ} {leaf parent : α}
    (h : rank leaf < rank parent) :
    leaf ≠ parent := by
  intro heq
  rw [heq] at h
  exact Nat.lt_irrefl _ h

end CollatzConjecture.DescentLeafRankResidual
