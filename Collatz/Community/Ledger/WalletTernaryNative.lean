import Collatz.Community.Ledger.WalletDifferentOriginal
import Collatz.Community.Ledger.WalletTernaryTables
import Collatz.Community.Ledger.WalletCriticalOriginalTickets
namespace CollatzConjecture.WalletTernaryNative
open WalletTernaryPorts (Cell owner donor arm)
open WalletTernaryTables (book)
open WalletCriticalSeeds (bits raw)
open WalletCriticalPhases (idx index_eq)
open WalletLadderWords (C up)
open Row314CommonRank (parent)
open Row314PrepaidFrontier (old)
open Row314PaidCrossed (PaidCrossed)
def phase (b:Bool) (R:ℕ):Prop:=∃e∈book b,R%e.m=e.r
theorem paid {b e} (mem:e∈book b) (z:ℕ):PaidCrossed old (idx b (e.r+e.m*z)):=by
  obtain ⟨_,_,price,lo,hi⟩:=WalletTernaryPorts.verified (WalletTernaryTables.verified mem) z
  have shape:owner b e z=parent (idx b (e.r+e.m*z)):=index_eq _ _
  have native:old (donor e z)<old (owner b e z):=by
    rw [show old (owner b e z)=Row314CostedPointed.K*(2^30*owner b e z) from WalletCriticalOriginalTickets.rates b _]
    exact (WalletCurrentGateBlocks.ceiling _).trans_lt (Nat.mul_lt_mul_of_pos_left price (Nat.succ_pos _))
  have cp:0<donor e z:=by unfold donor C;omega
  have unit:donor e z%9=1:=by unfold donor C;omega
  rw [shape] at lo hi native
  cases sw:e.crossed with
  | false=>exact Or.inl (Or.inr (Or.inr (Or.inl ⟨_,cp,unit,native,⟨_,_,by simpa [sw,arm] using lo⟩,⟨_,_,by simpa [sw,arm,up] using hi⟩⟩)))
  | true=>exact Or.inr ⟨_,cp,unit,native,⟨_,_,by simpa [sw,arm,up] using lo⟩,⟨_,_,by simpa [sw,arm,up] using hi⟩⟩
theorem buys {b R} (h:phase b R):PaidCrossed old (idx b R):=by
  obtain ⟨e,m,hit⟩:=h
  have id:e.r+e.m*(R/e.m)=R:=(congrArg (fun n:ℕ=>n+e.m*(R/e.m)) hit.symm).trans (Nat.mod_add_div _ _)
  exact id ▸ paid m _
theorem full {P:ℕ→Prop} (inv:∀ n,P n↔P (shortcutStep n)) {b R} (h:phase b R):
    Row314CommonRank.Below old P (raw b R)→ThreeLowPairRank.Q P (raw b R):=by
  rw [index_eq];exact Row314PaidCrossed.pay inv (buys h)
theorem no_source {b R} (h:phase b R):¬Row314ResidualBuyerRank.Source (idx b R):=fun source=>source.crossed (buys h)
#print axioms paid
#print axioms no_source
end CollatzConjecture.WalletTernaryNative
