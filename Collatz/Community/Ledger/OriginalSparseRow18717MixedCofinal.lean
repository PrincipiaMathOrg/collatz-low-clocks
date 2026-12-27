import Collatz.Community.Ledger.OriginalSparseRow18717Mixed
import Collatz.Community.Ledger.OriginalSparseSourceWalletExtension

/-! # The mixed row-18717 family has cofinally many actual sparse parents

Part lean-7886bc060845 (note n-0312d1f690), second module. `OriginalSparseRow18717Mixed.stepOn`
proves literal `StepOn F` at the original rank for the family `F` of physical parents on row 18717
at the cofactors `t = t₀ + 3^78 (1 + 2j)`. Here `F` is shown to contain actual members of the
paper's sparse set `S` above every bound: the class of sources `N1 + Q1 j`, `Q1 = 2^15 · 3^86`, has
the noncontracting forced 15-step prefix `OOEOOOOOOOEOEEO`, so `FullHorizonOccupancy.progression_iff`
gives cofinally many full-horizon live sources (`OriginalSparseRow18717Mixed.cofinal_live`), and the
paper row itself (`OriginalSparseSourceWalletExtension.row18717_mem`, part lean-2376951398c9) makes
each such parent a member of `S`.

So `F ∩ S` is infinite and every member of it has the literal original-wallet Step. Nothing here
asserts that `F` meets the nondegenerate `ResidualBand`. -/

namespace CollatzConjecture.OriginalSparseRow18717MixedCofinal

open TriplingOneFamilySparseRequests
open OriginalSparseFirstFailure (Sparse)
open OriginalSparseRow18717Mixed (row F cof)

/-- The row of the mixed family is the paper's row 18717. -/
theorem row_eq : row = OriginalSparseSourceWalletExtension.row18717 := rfl

theorem row_mem : row ∈ TriplingMersenneSupport.paperRequests :=
  OriginalSparseSourceWalletExtension.row18717_mem

/-- A live source on the family makes its physical parent a member of `S`. -/
theorem sparse_of_live {j : ℕ} (live : FullHorizonOccupancy.Live (source row (cof j))) :
    Sparse (parent row (cof j)) :=
  sparse_of_request row_mem (by decide) (OriginalSparseRow18717Mixed.parent_profile _)
    (OriginalSparseSourceWalletExtension.drops_false_of_live live)

/-- **Cofinal actual `S`.** Above every bound there is a member of `S ∩ F`. -/
theorem cofinal (K : ℕ) : ∃ B, K < B ∧ Sparse B ∧ F B := by
  obtain ⟨j, hK, live⟩ := OriginalSparseRow18717Mixed.cofinal_live K
  refine ⟨parent row (cof j), ?_, sparse_of_live live, j, rfl⟩
  have := OriginalSparseRow18717Mixed.parent_eq (cof j)
  omega

/-- **Step on an infinite actual family.** `F ∩ S` is unbounded and has literal Step at the
original rank. -/
theorem stepOn_cofinal :
    OneFamilyResidual.StepOn F ∧ ∀ K, ∃ B, K < B ∧ Sparse B ∧ F B :=
  ⟨OriginalSparseRow18717Mixed.stepOn, cofinal⟩

#print axioms row_mem
#print axioms sparse_of_live
#print axioms cofinal
#print axioms stepOn_cofinal

end CollatzConjecture.OriginalSparseRow18717MixedCofinal
