import Collatz.Community.Ledger.WalletCriticalDualPorts
import Collatz.Community.Ledger.WalletCurrentGateBlocks
import Collatz.Community.Ledger.Row314UnitContacts
import Collatz.Community.Ledger.Ray40HelperPrice
namespace CollatzConjecture.WalletCriticalOriginalTickets
open WalletCriticalSeeds
open Row314PrepaidFrontier (old)
open Row314CommonRank (parent Paid)
open Row314ResidualBuyerRank (Source)
open WalletCappedBlocks (Ticket)
open WalletLadderWords (C up)
open WalletCriticalPhases (idx index_eq)
local notation "T" => shortcutStep
theorem rates (b:Bool) (t:ℕ):old (raw b t)=Row314CostedPointed.K*(2^30*raw b t):=by
  cases b with
  | false=>
    change Row314CriticalOriginal.old (Row314Ray29Transfer.B t)=Row314CostedPointed.K*(2^30*Row314Ray29Transfer.B t)
    rw [Row314UnitContacts.price29]
    unfold Row314CriticalOriginal.L
    exact Nat.mul_assoc _ _ _
  | true=>exact Ray40HelperPrice.old_buyer t
theorem ticket (b:Bool) (a g t:ℕ) (pos:0<t ∨ g=0):
    let h:=idx b (x b (a+g) t)
    3^g*old (C (chart a g t))<old (parent h) ∧ Ticket old g h (chart a g t) (k b (a+g)) (Gclock a):=by
  have step:=WalletCriticalPrice.actual (fee:=old) (Nat.succ_pos _) WalletCurrentGateBlocks.ceiling rates b a g t pos
  have id:parentRay b (a+g) t=parent (idx b (x b (a+g) t)):=index_eq _ _
  rw [id] at step
  obtain ⟨v,w⟩:=owner_ends b (a+g) t
  obtain ⟨m,n⟩:=donor_ends a g t
  rw [id] at v w;rw [chart_eq] at m n
  exact ⟨step,(Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide:2≤3) g)).trans_lt step,v.trans m.symm,w.trans n.symm⟩
theorem local_paid (b:Bool) (u:ℕ):Paid old (idx b (x b 0 u)):=
  WalletCappedBlocks.buy (ticket b 0 0 u (Or.inr rfl)).2
theorem no_source (b:Bool) (u:ℕ):¬Source (idx b (x b 0 u)):=WalletCurrentGateBlocks.no_source (ticket b 0 0 u (Or.inr rfl)).2
theorem full {P:ℕ→Prop} (inv:∀ n,P n↔P (shortcutStep n)) (b:Bool) (u:ℕ):
    Row314CommonRank.Below old P (raw b (x b 0 u))→ThreeLowPairRank.Q P (raw b (x b 0 u)):=by
  rw [index_eq];exact Row314CommonRank.pay inv (local_paid b u)
theorem permanent (b:Bool) :
    let u:=3^1098*7
    (∀a≤256,Ticket old (256-a) (idx b (x b 256 u)) (chart a (256-a) u) (k b 256) (Gclock a)) ∧
    (∀j:ℕ,T^[j] (parentRay b 256 u)≠T^[j] (up (parentRay b 256 u))):=by
  refine ⟨fun a ha=>?_,WalletCriticalPhases.never b⟩
  have v:0<(3:ℕ)^1098*7:=by positivity
  simpa only [show a+(256-a)=256 by omega] using (ticket b a (256-a) _ (Or.inl v)).2
#print axioms full
#print axioms permanent
end CollatzConjecture.WalletCriticalOriginalTickets
