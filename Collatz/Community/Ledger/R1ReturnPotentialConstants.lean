import Mathlib

namespace R1ReturnPotentialConstants

/-- Occupation bound from a supermartingale-style drift hypothesis:
    explicit drift/noise constants lambda, C give the occupation estimate. -/
theorem occupation_of_drift {occ drift noise lam C : ℝ}
    (hlam : 0 < lam) (hdrift : lam * occ ≤ drift) (hnoise : drift ≤ C) :
    occ ≤ C / lam := by
  rw [le_div_iff₀ hlam]
  linarith

/-- Log-moment conditional: a log bound transfers through explicit constants. -/
theorem log_moment_transfer {m lam C : ℝ} (h : m ≤ C / lam) (hC : C / lam ≤ C + 1) :
    m ≤ C + 1 :=
  le_trans h hC

/-- Return potential sandwich from explicit upper/lower constants. -/
theorem return_potential_sandwich {R lo hi : ℝ} (h1 : lo ≤ R) (h2 : R ≤ hi) :
    lo ≤ hi ∧ lo ≤ R ∧ R ≤ hi :=
  ⟨le_trans h1 h2, h1, h2⟩

end R1ReturnPotentialConstants
