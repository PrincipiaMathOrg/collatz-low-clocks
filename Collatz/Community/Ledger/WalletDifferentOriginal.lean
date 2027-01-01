import Collatz.Community.Ledger.WalletTwoEndpoints
import Collatz.Community.Ledger.WalletOriginalLadder
namespace CollatzConjecture.WalletDifferentOriginal
open WalletDifferentReceipts (index place donor owner hand clock p q)
open WalletCappedBlocks (Ticket)
open WalletLadderWords (C up)
open Row314PrepaidFrontier (old)
open Row314CommonRank (parent Paid)
open Row314ResidualBuyerRank (Source)
local notation "T" => shortcutStep
set_option exponentiation.threshold 2048
theorem original (a g u:ℕ) (pos:0<u):
    3^g*old (C (place a g u))<old (parent (index (a+g) u)) ∧
    Ticket old g (index (a+g) u) (place a g u) (clock (a+g)) (hand a):=by
  have cap:Row314CostedPointed.K≤2^329:=by decide +kernel
  have f:=WalletDifferentPrice.cost (fee:=old) (fun n=>(WalletCurrentGateBlocks.ceiling n).trans (Nat.mul_le_mul_right _ cap)) WalletCurrentGateBlocks.floor a g u pos
  have parentEq:owner (a+g) u=parent (index (a+g) u):=WalletDifferentReceipts.row _ _
  have donorEq:=WalletDifferentReceipts.stock a g u
  rw [parentEq,donorEq] at f
  obtain ⟨A,B⟩:=WalletDifferentReceipts.caller (a+g) u
  obtain ⟨C',D'⟩:=WalletDifferentReceipts.guest a g u
  rw [parentEq] at A B;rw [donorEq] at C' D'
  exact ⟨f,(Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide:2≤3) g)).trans_lt f,A.trans C'.symm,B.trans D'.symm⟩
theorem tiers (G u:ℕ) (pos:0<u):
    (∀a≤G,3^(G-a)*old (C (place a (G-a) u))<old (parent (index G u)) ∧
      Ticket old (G-a) (index G u) (place a (G-a) u) (clock G) (hand a)) ∧
    Paid old (index G u) ∧ ¬Source (index G u):=by
  have all (a:ℕ) (ha:a≤G):=original a (G-a) u pos
  have ok (a:ℕ) (ha:a≤G):a+(G-a)=G:=by omega
  have first:Ticket old G (index G u) (place 0 G u) (clock G) (hand 0):=by simpa only [Nat.zero_add] using (original 0 G u pos).2
  exact ⟨fun a ha=>by simpa only [ok a ha] using all a ha,WalletCappedBlocks.buy first,WalletCurrentGateBlocks.no_source first⟩
theorem strict (G d t:ℕ) (tp:0<t):
    let u:=2^d*t
    (∀a≤G,Ticket old (G-a) (index G u) (place a (G-a) u) (clock G) (hand a)) ∧
    (∀j≤clock G+d,T^[j] (parent (index G u))≠T^[j] (9*parent (index G u)-1)) ∧ ¬Source (index G u):=by
  have got:=tiers G (2^d*t) (Nat.mul_pos (by positivity) tp)
  have same:owner G (2^d*t)=parent (index G (2^d*t)):=WalletDifferentReceipts.row _ _
  exact ⟨fun a ha=>(got.1 a ha).2,fun j hj=>by simpa only [same,up] using WalletDifferentSeparation.strict G d t j hj,got.2.2⟩
theorem permanent257 :
    (∀a≤256,Ticket old (256-a) (index 256 7) (place a (256-a) 7) (clock 256) (hand a)) ∧
    (∀j:ℕ,T^[j] (parent (index 256 7))≠T^[j] (9*parent (index 256 7)-1)) ∧ ¬Source (index 256 7):=by
  have got:=tiers 256 7 (by decide)
  have same:owner 256 7=parent (index 256 7):=WalletDifferentReceipts.row _ _
  exact ⟨fun a ha=>(got.1 a ha).2,fun j=>by simpa only [same,up] using WalletDifferentPermanent.forever (Or.inl WalletDifferentPermanent.seed256) j,got.2.2⟩
#print axioms tiers
#print axioms strict
#print axioms permanent257
end CollatzConjecture.WalletDifferentOriginal
