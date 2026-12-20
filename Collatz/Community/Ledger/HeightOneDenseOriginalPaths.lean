import Collatz.Community.Ledger.HeightOneDenseOriginalDepth
import Collatz.Community.Ledger.Row314FundedBasin

namespace CollatzConjecture.HeightOneDenseOriginalPaths

open Row314FundedBasin (Path supports_iff_path)
open Row314CriticalTransfer (Valid)
open Row314CriticalOriginal (old)
open OneFamilyChainEndToEnd (V)
open HeightOneDyadicRefinements (DenseBuy odd_progression all_of_failure_progression)
open HeightOneDenseOriginalBuyers (Paid)

/-- The fee on each edge is tested against the original budget of its own system. -/
def Funded (z : ℕ) : Prop :=
  let b := 1+z
  (Valid b → Path old (old b) b (9*b-1)) ∧ Path V (V b) b (9*b-1)

theorem funded_iff (z : ℕ) : Funded z ↔ Paid z := by
  let b := 1+z
  constructor
  · rintro ⟨three,sparse⟩
    exact ⟨fun P inv valid below =>
      (supports_iff_path old b (old b)).mpr (three valid) P inv below,
      fun P inv below => (supports_iff_path V b (V b)).mpr sparse P inv below⟩
  · rintro ⟨three,sparse⟩
    exact ⟨fun valid => (supports_iff_path old b (old b)).mp
      (fun P inv below => three P inv valid below),
      (supports_iff_path V b (V b)).mp sparse⟩

theorem dense_paths : DenseBuy Funded := by
  intro a d
  obtain ⟨r,e,paid⟩ := HeightOneDenseOriginalDepth.dense_original a d
  exact ⟨r,e,fun j => (funded_iff _).mpr (paid j)⟩

theorem mixed_paths (base stride : ℕ) (odd : stride%2=1) :
    DenseBuy (fun n => Funded (base+stride*n)) :=
  odd_progression dense_paths base stride odd

theorem both_of_persistent_disconnection
    (persist : ∀ z, ¬ Funded z → ∃ a d : ℕ, ∀ k : ℕ, ¬ Funded (a+2^d*k)) :
    Row314CrossedFloorBatchCriterion.Remaining ReachesOne ∧
    OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 := by
  have every := all_of_failure_progression dense_paths persist
  exact HeightOneDenseOriginalBuyers.original_pair (fun z => (funded_iff z).mp (every z))

#print axioms funded_iff
#print axioms mixed_paths
#print axioms both_of_persistent_disconnection
end CollatzConjecture.HeightOneDenseOriginalPaths
