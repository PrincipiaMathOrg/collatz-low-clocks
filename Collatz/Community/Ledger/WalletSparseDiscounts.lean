import Collatz.Community.Ledger.PairedWalkDensity
import Collatz.Community.Ledger.WalletOriginalDiscountIdeal
import Collatz.Community.Ledger.WalletDirectSource
namespace CollatzConjecture.WalletSparseDiscounts
open PairedWalk (Sparse)
open WalletOriginalDiscountIdeal (AnyDiscount)
theorem original : Sparse AnyDiscount :=by
  exact WalletOriginalDiscountIdeal.original
    ⟨Sparse.subset,Sparse.empty,Sparse.union,Sparse.image⟩
    Sparse.singleton (fun a b ap bp=>PairedWalk.sparse_parent a b ap bp (fun _ h=>h))
theorem source_sparse : Sparse Row314ResidualBuyerRank.Source :=by
  apply PairedWalk.sparse_parent 82 288 (by decide) (by decide)
  intro h src j eq
  exact WalletDirectSource.exclude (e:=h) (B:=82+288*h) (j:=j) rfl eq src
#print axioms source_sparse
#print axioms original
end CollatzConjecture.WalletSparseDiscounts
