import Collatz.Community.Ledger.WalletSharedBlocks
namespace CollatzConjecture.WalletCappedBlocks
open Row314CommonRank (Paid parent)
open WalletDenseTritUpper (C)
local notation "T" => shortcutStep
def Ticket (fee:ℕ→ℕ) (g x n K J:ℕ) :=
  2^g*fee (C n)<fee (parent x) ∧ T^[K] (parent x)=T^[J] (C n) ∧
    T^[K] (9*parent x-1)=T^[J] (9*C n-1)
theorem buy {fee:ℕ→ℕ} {g x n K J:ℕ} (t:Ticket fee g x n K J) : Paid fee x :=by
  obtain ⟨cut,lo,hi⟩:=t
  have cp:0<C n:=by unfold C;omega
  have tag:C n%9=1:=by unfold C;omega
  exact Or.inr (Or.inr (Or.inl ⟨_,cp,tag,(Nat.le_mul_of_pos_left _ (by positivity:0<2^g)).trans_lt cut,⟨_,_,lo⟩,⟨_,_,hi⟩⟩))
theorem bank (fee:ℕ→ℕ) (R:ℕ) (ceil:∀ n,fee (C n)≤2^R*C n) (floor:∀ x,parent x≤fee (parent x)) (N g:ℕ) :
   ∃ b d K J e v,0<d ∧ ∀ t,∀ i<N,Ticket fee g (b+d*t+i) (e+v*t) K J :=by
  obtain ⟨b,d,K,J,e,v,dp,old⟩:=WalletGateBlocks.blocks N (g+R) id (fun _=>rfl) (fun _=>le_rfl)
  refine ⟨b,d,K,J,e,v,dp,?_⟩
  intro t i hi
  obtain ⟨cut,lo,up,_⟩:=old i hi t
  change 2^(g+R)*C (e+v*t)<parent (b+d*t+i) at cut
  refine ⟨?_,lo,up⟩
  calc
    _≤2^g*(2^R*C (e+v*t)):=Nat.mul_le_mul_left _ (ceil _)
    _=2^(g+R)*C (e+v*t):=by rw [pow_add];ring
    _<fee (parent _):=cut.trans_le (floor _)
#print axioms bank
end CollatzConjecture.WalletCappedBlocks
