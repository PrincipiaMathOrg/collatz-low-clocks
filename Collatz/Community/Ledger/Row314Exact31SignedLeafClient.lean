import Collatz.Community.Ledger.Row314Exact31SignedLeaf

namespace CollatzConjecture.Row314Exact31SignedLeafClient
open Row314Exact31ThirdCharge (buyer)

/-- This observed buyer charge selects one of the two registered original wallets. -/
theorem original (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (1391878+4782969*j))) :
    ThreeLowPairRank.Q P (buyer (1391878+4782969*j)) := by
  apply Row314Exact31SignedLeaf.original _ inv prior
  apply (Row314Exact31ThirdCharge.read_address _ _ _).mpr
  exact ⟨j,rfl⟩

#print axioms original
end CollatzConjecture.Row314Exact31SignedLeafClient
