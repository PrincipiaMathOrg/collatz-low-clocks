import Collatz.Community.Ledger.WalletBoundedSeedLoop
import Collatz.Community.Ledger.WalletCalledSisterCore
namespace CollatzConjecture.WalletBoundedPaid
open Row314CommonRank (parent Paid)
open WalletWholeCalledExit (B O Y)
open WalletCalledSisterCore (L)
open Row314SeedContraction (Loop)
open ThreeRow224Price (Live)
local notation "T" =>shortcutStep

def Meet (H x y : ℕ) :=∃ i≤H,∃ j≤H,T^[i] x=T^[j] y
def Bounded (W : ℕ→ℕ) (h H : ℕ) : Prop :=
 (∃ i≤H,T^[i] (parent h)=T^[i] (9*parent h-1)) ∨
 (∃ a j k o t,j+k≤H ∧ h=a+2^(j+k)*t ∧ Loop j k o (parent a) ∧
    Loop j k o (9*parent a-1) ∧ W (parent (a+2^j*(3^o*t)))<W (parent h)) ∨
 (∃ c,0<c ∧ c%9=1 ∧ W c<W (parent h) ∧ Meet H (parent h) c ∧ Meet H (9*parent h-1) (9*c-1)) ∨
 (Row314SmallerPaths.Covered h ∧ ∀ c,Live c → c%288=82 → c<parent h → W c<W (parent h))

theorem exhaust (W : ℕ→ℕ) (h : ℕ) : Paid W h ↔ ∃ H,Bounded W h H :=by
 constructor
 · rintro (⟨i,eq⟩|⟨a,j,k,o,t,e,l,u,p⟩|⟨c,cp,cr,pr,⟨i,j,lo⟩,⟨k,l,hi⟩⟩|ord)
   · exact ⟨i,.inl ⟨i,le_rfl,eq⟩⟩
   · exact ⟨j+k,.inr (.inl ⟨a,j,k,o,t,le_rfl,e,l,u,p⟩)⟩
   · refine ⟨i+j+k+l,.inr (.inr (.inl ⟨c,cp,cr,pr,⟨i,by omega,j,by omega,lo⟩,⟨k,by omega,l,by omega,hi⟩⟩))⟩
   · exact ⟨0,.inr (.inr (.inr ord))⟩
 · rintro ⟨H,⟨i,_,eq⟩|⟨a,j,k,o,t,_,e,l,u,p⟩|⟨c,cp,cr,pr,⟨i,_,j,_,lo⟩,⟨k,_,l,_,hi⟩⟩|ord⟩
   · exact .inl ⟨i,eq⟩
   · exact .inr (.inl ⟨a,j,k,o,t,e,l,u,p⟩)
   · exact .inr (.inr (.inl ⟨c,cp,cr,pr,⟨i,j,lo⟩,⟨k,l,hi⟩⟩))
   · exact .inr (.inr (.inr ord))

theorem excluded {W : ℕ→ℕ} {h v H : ℕ} (address : parent h=O v) (base : 26≤H)
    (native : ∀ i≤H,∀ n≤2*B v,∀ j≤H,T^[j] n≠T^[i] (9*O v-1))
    (ports : ∀ c,0<c → W c<W (O v) → ∀ i≤H,∀ j≤H,T^[j] (9*c-1)≠T^[i] (9*O v-1))
    (costly : ∃ c,Live c ∧ c%288=82 ∧ c<O v ∧ W (O v)≤W c) : ¬Bounded W h H :=by
 rintro (⟨i,clk,e⟩|⟨a,j,k,o,t,within,hform,_,loop,price⟩|⟨c,cp,_,pr,_,⟨i,hi,j,hj,eq⟩⟩|⟨_,all⟩)
 · rw [address] at e
   have arm: T^[26] (O v)=L v :=(WalletCalledSisterCore.arms v).1
   have cheap:L v≤2*B v :=by unfold L B;omega
   rcases le_total (26 : ℕ) i with reached | early
   · obtain ⟨d,di⟩:=Nat.exists_eq_add_of_le reached
     have fact:i=d+26:=by omega
     apply native i clk (L v) cheap d (by omega)
     nth_rw 1 [fact] at e
     rw [Function.iterate_add_apply,arm] at e
     exact e
   · have lifted:=congrArg (T^[26-i]) e
     have plus:26-i+i=26:=by omega
     simp only [←Function.iterate_add_apply,plus,arm] at lifted
     exact native 26 base (L v) cheap 0 (by omega) lifted
 · let c:=parent (a+2^j*(3^o*t))
   have eq:=WalletBoundedSeedLoop.upper (t:=t) loop
   rw [←hform,address] at eq
   rw [address] at price
   exact ports c (by dsimp [c,parent];omega) price (j+k) within j (by omega) eq.symm
 · rw [address] at eq pr
   exact ports c cp pr i hi j hj eq.symm
 · obtain ⟨c,live,row,less,fee⟩:=costly
   rw [address] at all
   exact (all c live row less).not_ge fee

#print axioms exhaust
#print axioms excluded
end CollatzConjecture.WalletBoundedPaid
