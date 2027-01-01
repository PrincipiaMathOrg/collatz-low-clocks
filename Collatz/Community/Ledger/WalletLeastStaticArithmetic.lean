import Collatz.Community.Ledger.WalletLeastStaticCharts
import Collatz.Community.Ledger.WalletStaticOwnerReference
namespace CollatzConjecture.WalletLeastStaticArithmetic
open WalletWholeCalledExit (Y O)
set_option exponentiation.threshold 1200
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

private theorem owner_line {U W v:ℕ} (head:Y v+112=2^199*U) (shell:3^130*U=5+2^240*W) :
    123329495011708990974900260817232214728824366796574324605061468433916083*O v+1196399277092224325747163495990176004860141392906140709186912862523014666=2^465*W :=by
  have eq : 3^130*U=5+2^117*(2^123*W):=by
    rw [←Nat.mul_assoc];exact shell
  have line:=WalletAdditiveOwner.owner eq head
  change _=2^342*2^123*W
  rw [Nat.mul_assoc]
  exact line

theorem first_cash {U W v c:ℕ} (head:Y v+112=2^199*U) (shell:3^130*U=5+2^240*W)
    (eq:3^15*c+54653182968762362=2^221*W) : 2^30*c<O v :=by
  have h:=owner_line head shell
  norm_num at h eq ⊢
  linarith only [h,eq,Nat.zero_le c]

theorem unit_cash {U W v c:ℕ} (head:Y v+112=2^199*U) (shell:3^130*U=5+2^240*W)
    (eq:3^16*c+9745786751631027858331214=2^249*W) : c<O v :=by
  have h:=owner_line head shell
  norm_num at h eq ⊢
  linarith only [h,eq,Nat.zero_le c]
#print axioms first
#print axioms unit
#print axioms first_cash
#print axioms unit_cash
end CollatzConjecture.WalletLeastStaticArithmetic
