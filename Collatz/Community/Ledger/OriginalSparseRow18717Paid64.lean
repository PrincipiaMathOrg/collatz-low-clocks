import Collatz.Community.Ledger.OriginalSparseRow18717Window
import Collatz.Community.Ledger.OriginalSparseOtherRowPrices

namespace CollatzConjecture.OriginalSparseRow18717Extension

open FullHorizonOccupancy OriginalSparseRow18717Clocks
open OriginalSparseFirstFailure (Sparse)
open OneFamilyChainEndToEnd (V)

/-- Cofinal genuine row-18717 sources pay the complete 64-stride interval
at the original sparse rank. Both finite price-table premises are discharged. -/
theorem cofinal_paid_64_strides (K : ℕ) :
    ∃ u, K < src u ∧ Live (src u) ∧ Sparse (physical u) ∧
      (cofactor u)%6561=960 ∧ (cofactor u)%2^64=679826368917708954 ∧
      ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) →
        TriplingAgreementBelowWith V P (physical u) →
        ∀ x : ℕ, 0 < x → x ≤ src u + 6879707135 → (P x ↔ P 1) := by
  obtain ⟨u,large,alive,sp,paid⟩ := cofinal_at_original_rank_of_prices
    (fun _ mem => OriginalSparseSharpSourcePrice.paper_affine_bound mem)
    (fun _ mem h₁ h₂ => OriginalSparseSourceWalletExtension.parent_le_of_other
      OriginalSparseOtherRowPrices.other_rows mem h₁ h₂) K
  have residues := (cofactor_iff (cofactor u)).mpr ⟨u,rfl⟩
  exact ⟨u,large,alive,sp,residues.1,residues.2,paid⟩

end CollatzConjecture.OriginalSparseRow18717Extension
