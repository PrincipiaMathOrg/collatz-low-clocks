import Collatz.Community.Ledger.WalletPoleRawUpgrade
import Collatz.Community.Ledger.WalletUniversalPoleCompletion
namespace CollatzConjecture.WalletPoleOriginalUpgrade
open Row314PrepaidFrontier (old)
open Row314CostedPointed (K)
open Row314SmallerTransfers (Meets)
open WalletPoleRawUpgrade (port)

theorem original (g k : ℕ) (room : 2*g≤k)
    (B : ℕ→ℕ) (x s : ℕ) (unit : s.Coprime 3) (cross : Bool)
    (left : ∀ t, Meets (B t) (port cross (1+9*(x+s*t))))
    (right : ∀ t, Meets (9*B t-1) (port (!cross) (1+9*(x+s*t))))
    (budget : ∀ t,K*(1+9*(x+s*t))≤2^g*old (B t)) :
    ∃ r, r < 3^k*3^36 ∧ ∀ t, ∃ D, let b:=B (r+3^k*3^36*t)
      0<D ∧ D%9=1 ∧ old D<old b ∧ Meets b (port cross D) ∧ Meets (9*b-1) (port (!cross) D) := by
  apply WalletPoleRawUpgrade.upgrade (W:=old) (K:=K) (g:=g) (J:=5+k+44)
    (WalletUniversalPoleCompletion.sale g k room) (Nat.succ_pos _) B x s _ cross left right budget
  rw [←pow_add]
  exact unit.pow_right _

#print axioms original
end CollatzConjecture.WalletPoleOriginalUpgrade
