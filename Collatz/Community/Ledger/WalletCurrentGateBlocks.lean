import Collatz.Community.Ledger.WalletCappedBlocks
import Collatz.Community.Ledger.WalletGateTariff
import Collatz.Community.Ledger.WalletSourceEmptiness
namespace CollatzConjecture.WalletCurrentGateBlocks
open Row314CommonRank (Paid parent)
open Row314PrepaidFrontier (old)
open Row314ResidualBuyerRank (Source)
open Row314CostedPointed (K)
open WalletDenseTritUpper (C)
open WalletCappedBlocks (Ticket)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option exponentiation.threshold 2048
set_option maxRecDepth 12000
theorem floor (x:ℕ) : x≤old x :=by
  classical
  by_cases hit:OriginalMarkedOwner.Mark Extra x
  · exact (show old x=x from Row314CostlyTerminalLift.at_discount hit).ge
  · have eq:old x=K*OriginalMarkedOwner.tariff x:=Row314CostlyTerminalLift.at_retained hit
    rw [eq]
    exact (WalletRowOriginalPrice.physical x).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
theorem ceiling (n:ℕ) : old (C n)≤K*C n :=by
  have h:old (C n)≤K*OriginalMarkedOwner.tariff (C n):=Row314BatchMixedPrice.ceiling Extra (C n)
  simpa only [WalletDenseTritOriginal.fee] using h
theorem no_source {g x n i j:ℕ} (hit:Ticket old g x n i j) : ¬Source x :=
  fun s=>s.crossed (Or.inl (WalletCappedBlocks.buy hit))
theorem blocks (N g:ℕ) : ∃ b d i j e v,0<d ∧ ∀ t,∀ a<N,
    Ticket old g (b+d*t+a) (e+v*t) i j ∧ ¬Source (b+d*t+a) :=by
  have cap:K≤2^329:=by decide +kernel
  obtain ⟨b,d,i,j,e,v,dp,ok⟩:=WalletCappedBlocks.bank old 329 (fun n=>(ceiling n).trans (Nat.mul_le_mul_right _ cap))
    (fun x=>floor (parent x)) N g
  exact ⟨b,d,i,j,e,v,dp,fun t a ha=>⟨ok t a ha,no_source (ok t a ha)⟩⟩
theorem criterion (covered:ℕ→Prop)
    (book:∀ x,covered x→∃ g n i j,Ticket old g x n i j) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ ∀ x,¬covered x→¬Source x :=by
  rw [←WalletSourceEmptiness.empty_iff]
  constructor
  · intro empty x _;exact empty x
  · intro rest x
    by_cases h:covered x
    · obtain ⟨_,_,_,_,t⟩:=book x h;exact no_source t
    · exact rest x h
#print axioms blocks
#print axioms criterion
end CollatzConjecture.WalletCurrentGateBlocks
