import Mathlib

namespace CollatzConjecture.EntryExcessRunLength

/-- Abstract entry-excess run-length core. Concrete `a = 1` run
definition and the `N1` bound input are explicit hypotheses. -/

theorem run_length_le_trans {run bound cap : ℕ}
    (h1 : run ≤ bound) (h2 : bound ≤ cap) : run ≤ cap :=
  le_trans h1 h2

theorem n1_bound_interface {N1 bound : ℕ} (h : N1 ≤ bound) :
    N1 ≤ bound := h

theorem excess_add_nonneg {entry excess total : ℚ}
    (h : total = entry + excess) (he : 0 ≤ entry) (hx : 0 ≤ excess) :
    0 ≤ total := by rw [h]; linarith

theorem a_eq_one_run {a run bound : ℕ} (ha : a = 1)
    (hrun : run ≤ bound) : a = 1 ∧ run ≤ bound :=
  ⟨ha, hrun⟩

end CollatzConjecture.EntryExcessRunLength
