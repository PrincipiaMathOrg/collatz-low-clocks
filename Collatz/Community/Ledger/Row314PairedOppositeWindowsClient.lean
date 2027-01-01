import Collatz.Community.Ledger.Row314PairedOppositeIssuer

namespace CollatzConjecture.Row314PairedOppositeWindowsClient

open Row314CriticalOriginal (old)
open OneFamilyChainEndToEnd (V)
open Row314OriginalPriceWindow (FirstOpposite scale)
open TriplingMersenneSupport (S)
open TriplingOneFamilySparseRequests (Q)
open TriplingFullHorizonResidual (Residual4)
open Row314PairedOppositeIssuer (PricedIssue)

/-- One least opposite witnesses both indices and has an original separating issuer.
The original Sparse payer is residual as well. -/
theorem at_both_prices {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) {b c : ℕ}
    (pb : 0 < b) (floorB : b ≤ old b) (belowB : Row314CommonRank.Below old P b)
    (badB : ¬ThreeLowPairRank.Q P b) (pc : 0 < c) (keep : S c)
    (belowC : TriplingAgreementBelowWith V P c) (badC : ¬Q P c) :
    Residual4 c ∧ ∃ m, FirstOpposite P m ∧ m%2=1 ∧ old b < 2^1029*m ∧
      m ≤ 4*b-1 ∧ V c < 196609*m ∧ m ≤ 4*c-1 ∧ c%144=10 ∧ V c=c ∧
      PricedIssue P b c m ∧ ∃ i : Fin 1032, ∃ j : Fin 21,
        2^Nat.log2 m = scale b i ∧ scale b i = scale c j := by
  obtain ⟨m,h⟩ := Row314PairedOppositeWindows.common_window
    inv pb floorB belowB badB pc keep belowC badC
  obtain ⟨i,j,ei,ej⟩ := h.scales
  exact ⟨Row314PairedOppositeIssuer.sparse_payer_residual inv h keep badC,
    m,h.first,h.odd,h.three_price,h.three_upper,h.sparse_price,h.sparse_upper,
    h.sparse_residue,h.sparse_rank,Row314PairedOppositeIssuer.issued_above_both inv h belowB belowC,
    i,j,ei,ei.symm.trans ej⟩

#print axioms at_both_prices

end CollatzConjecture.Row314PairedOppositeWindowsClient
