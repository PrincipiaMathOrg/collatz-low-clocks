import Mathlib

namespace CollatzConjecture.BlockMoveDeltaAntisymmetry

/-- Equal-length (s = t) slice only. The general unequal-length merging
statement is NOT claimed here; it is superseded by the corrected sign
factorization part. -/
theorem delta_antisymmetry (W phi alpha m rho : ℝ) (s : Nat)
    (S : ℝ) (hS : S = (phi ^ s - 1) / (phi - 1)) :
    let deltaR := W * (-(phi ^ s - 1) * m + alpha * (rho - 1) * S)
    let deltaL := W * ((phi ^ s - 1) * m - alpha * (rho - 1) * S)
    deltaL = -deltaR ∧ min deltaR deltaL ≤ 0 := by
  intro deltaR deltaL
  have h : deltaL = -deltaR := by
    simp only [deltaR, deltaL]
    ring
  refine ⟨h, ?_⟩
  by_cases hsign : 0 ≤ deltaR
  · have : deltaL ≤ 0 := by rw [h]; linarith
    exact le_trans (min_le_right _ _) this
  · push_neg at hsign
    exact le_trans (min_le_left _ _) (le_of_lt hsign)

/-- Specialization to the stated parameters phi ∈ {2, 2/3}, W > 0, s ≥ 1. -/
theorem delta_antisymmetry_stated (W phi alpha m rho : ℝ) (s : Nat)
    (hW : 0 < W) (hphi : phi = 2 ∨ phi = 2 / 3) (hs : 1 ≤ s) :
    let S := (phi ^ s - 1) / (phi - 1)
    let deltaR := W * (-(phi ^ s - 1) * m + alpha * (rho - 1) * S)
    let deltaL := W * ((phi ^ s - 1) * m - alpha * (rho - 1) * S)
    deltaL = -deltaR ∧ min deltaR deltaL ≤ 0 := by
  intro S deltaR deltaL
  exact delta_antisymmetry W phi alpha m rho s S rfl

end CollatzConjecture.BlockMoveDeltaAntisymmetry
