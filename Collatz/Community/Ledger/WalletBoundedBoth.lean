import Collatz.Community.Ledger.WalletBoundedPaid
namespace CollatzConjecture.WalletBoundedBoth
open WalletBoundedPaid (Meet Bounded)
open Row314CommonRank (parent)
open WalletWholeCalledExit (B O)
open WalletCalledSisterCore (L)
open Row314SeedContraction (Loop)
open ThreeRow224Price (Live)
local notation "T" =>shortcutStep

theorem lower {a j k o t : ℕ} (cycle : Loop j k o (parent a)) :
    T^[j+k] (parent (a+2^(j+k)*t))=T^[j] (parent (a+2^j*(3^o*t))) :=by
  have lift (x : ℕ) : parent (a+x)=parent a+288*x :=by unfold parent;omega
  rw [lift,lift,show 288*(2^(j+k)*t)=2^(j+k)*(288*t) by ring,
    show 288*(2^j*(3^o*t))=2^j*(3^o*(288*t)) by ring]
  exact WalletBoundedSeedLoop.loop cycle _

theorem excluded {W : ℕ→ℕ} {h v H : ℕ} (address : parent h=O v) (base : 26≤H)
    (native : ∀ i≤H,∀ n≤2*B v,∀ j≤H,T^[j] n≠T^[i] (9*O v-1))
    (ports : ∀ c,0<c → W c<W (O v) → Meet H (O v) c → ¬Meet H (9*O v-1) (9*c-1))
    (costly : ∃ c,Live c ∧ c%288=82 ∧ c<O v ∧ W (O v)≤W c) : ¬Bounded W h H :=by
 rintro (⟨i,clk,e⟩|⟨a,j,k,o,t,within,hform,lowerLoop,loop,price⟩|⟨c,cp,_,pr,lower,upper⟩|⟨_,all⟩)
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
   have low:=lower (t:=t) lowerLoop
   rw [←hform,address] at low
   exact ports c (by dsimp [c,parent];omega) price ⟨j+k,within,j,by omega,low⟩
     ⟨j+k,within,j,by omega,eq⟩
 · rw [address] at lower upper pr
   exact ports c cp pr lower upper
 · obtain ⟨c,live,row,less,fee⟩:=costly
   rw [address] at all
   exact (all c live row less).not_ge fee


#print axioms excluded
end CollatzConjecture.WalletBoundedBoth
