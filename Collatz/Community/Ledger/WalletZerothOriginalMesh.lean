import Collatz.Community.Ledger.WalletZerothGateFees
import Collatz.Community.Ledger.WalletRowOriginalPrice
namespace CollatzConjecture.WalletZerothOriginalMesh
open OriginalMarkedOwner (tariff)
open WalletWholeCalledExit (Y O)
theorem cofinal (i:Fin 27) (t bits suffix bound:ℕ) :
    ∃ v≥bound, v%27=i.val ∧ ∃ U V H, Y v+112=2^199*U ∧
      3^130*U=5+2^(240+t)*V ∧ V≡suffix [MOD 2^bits] ∧ H≤512+t ∧
      WalletBoundedPaid.Bounded tariff (O v/288) H :=
  WalletZerothMesh.cofinal tariff (fun j n=>(WalletZerothGateFees.fee j n).le)
    (fun v=>WalletRowOriginalPrice.physical _) i t bits suffix bound
#print axioms cofinal
end CollatzConjecture.WalletZerothOriginalMesh
