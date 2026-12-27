import Collatz.Community.Ledger.Row314ResidualBuyerRank
namespace CollatzConjecture.WalletDirectSource
open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source)
theorem exclude {e B j : ℕ} (eq : parent e=B) (contact : shortcutStep^[j] B=shortcutStep^[j] (9*B-1)) : ¬Source e :=by
  intro src
  apply src.crossed
  exact Or.inl (Or.inl ⟨j,eq.symm ▸ contact⟩)
#print axioms exclude
end CollatzConjecture.WalletDirectSource
