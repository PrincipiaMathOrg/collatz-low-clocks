import Collatz.Community.Ledger.HeightOneSparseSixCharge

namespace CollatzConjecture.HeightOneSparseSixChargeClient
open HeightOneSparseJacobiOriginal (OnShell)
open OneFamilySparsePureBinary (buyer35 buyer66)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyResidual (StepOn)

theorem shells : OnShell ![1,1,2792,2792,2795,2795,1284232,1284232] (buyer35 0) ∧
    OnShell ![1,1,471910,471910,992663,992663,59512812578,59512812578] (buyer66 0) := by
  simp [OnShell,Fin.sum_univ_succ,buyer35,buyer66] <;> decide +kernel

theorem all_original : StepOn Residual4 ↔ StepOn (fun b => Residual4 b ∧ ¬ HeightOneSparseSixCharge.Hits b) :=
  HeightOneSparseSixCharge.remaining

#print axioms shells
#print axioms all_original
end CollatzConjecture.HeightOneSparseSixChargeClient
