import Collatz.Community.Ledger.HeightOnePairedRecords
import Collatz.Community.Ledger.TriplingFullHorizonResidual

namespace CollatzConjecture.HeightOnePairedSparse

open HeightOnePairedRecords (Earlier)
open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)

def Representatives (clock : ℕ → ℕ) (b : ℕ) : Prop :=
  TriplingFullHorizonResidual.Residual4 b ∧ ¬Earlier shortcutStep V (clock b) b

theorem original_iff (clock : ℕ → ℕ) :
    StepOn TriplingFullHorizonResidual.Residual4 ↔ StepOn (Representatives clock) := by
  constructor
  · intro done P inv b pos src both below
    exact done P inv b pos src both.1 below
  · intro done P inv b pos src residual below
    by_cases hit : Earlier shortcutStep V (clock b) b
    · exact HeightOnePairedRecords.comparison inv hit below
    · exact done P inv b pos src ⟨residual,hit⟩ below

theorem sparse_fee {b : ℕ} (src : TriplingMersenneSupport.S b) : V b = b := by
  exact TriplingOneFamilySparseRequests.rank_at_sparse src

#print axioms original_iff
#print axioms sparse_fee
end CollatzConjecture.HeightOnePairedSparse
