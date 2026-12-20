import Collatz.Community.Ledger.WalletOriginalLadder
import Collatz.Community.Ledger.WalletLadderGlobal
namespace CollatzConjecture.WalletLadderFullSavings
open PairedWalk (Sparse)
open WalletLadderGlobal (stride)
open WalletLadderWords (C)
open Row314CommonRank (parent Paid)
open Row314PrepaidFrontier (old)
open Row314ResidualBuyerRank (Source)
open WalletCappedBlocks (Ticket)
def Portfolio (G h:ℕ):Prop:=∃ t i H:ℕ,0<t ∧ i<stride G ∧ h=WalletOriginalLadder.index G t i ∧
    (∀a≤G,3^(G-a)*old (C (3^a*t))<old (parent h) ∧ Ticket old (G-a) h (3^a*t) H H) ∧ Paid old h ∧ ¬Source h
theorem full (G:ℕ):Sparse (fun h=>¬Portfolio G h):=by
  apply WalletLadderGlobal.cover G
  intro d r hit l pos i w no
  exact no ⟨_,i,20+d,pos,w,rfl,WalletOriginalLadder.original hit l pos w⟩
theorem weak (G:ℕ):Sparse (fun h=>¬∃ n H:ℕ, Ticket old G h n H H):=by
  apply (full G).subset
  intro h no hp
  obtain ⟨t,i,H,_,_,_,p,_,_⟩:=hp
  have k:=(p 0 (Nat.zero_le G)).2
  simp only [Nat.sub_zero,pow_zero,one_mul] at k
  exact no ⟨_,_,k⟩
#print axioms full
#print axioms weak
end CollatzConjecture.WalletLadderFullSavings
