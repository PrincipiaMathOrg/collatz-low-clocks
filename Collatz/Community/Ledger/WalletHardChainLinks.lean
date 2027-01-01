import Collatz.Community.Ledger.WalletHardChainWords
namespace CollatzConjecture.WalletHardChainLinks
open Lower16DutyEndpoints (b)
open WalletHardDonorBase (donor)
open WalletHardChainBase (other)
open WalletHardSharpSpine (Head)
open Row314SmallerTransfers (Meets)
def New (t : ℕ) : Prop :=
  (∃ k w,Head (28+2*k) t w ∧ (3^(k+7)*w)%128=35) ∨
  (∃ k w j u v,Head (29+2*k) t w ∧ 3+27*(3^(k+8)*w)=2^(j+1)*u ∧ 3^j*u=4*v+3)
theorem links {t : ℕ} (hit : New t) : Meets (b t) (9*other t-1) ∧ Meets (other t) (9*donor t-1) :=by
  rcases hit with ⟨k,w,head,digits⟩|⟨k,w,j,u,v,head,eq,phase⟩
  · obtain ⟨bl,du⟩:=WalletHardDonorWords.even_shapes head
    obtain ⟨fl,fu⟩:=WalletHardChainWords.even_shapes head
    refine ⟨⟨7+(2*k+78),7+(2*k+94),?_⟩,⟨_,_,fl.trans du.symm⟩⟩
    rw [Function.iterate_add_apply (m:=7) (n:=2*k+78),Function.iterate_add_apply (m:=7) (n:=2*k+94),bl,fu]
    exact WalletHardChainWords.even_word digits
  · obtain ⟨bl,du⟩:=WalletHardDonorWords.odd_shapes head
    obtain ⟨fl,fu⟩:=WalletHardChainWords.odd_shapes head
    let Y:=3^(k+8)*w
    have val : (1+27*Y)+2=2^(j+1)*u :=by dsimp [Y];omega
    have join:=WalletConsecutiveHalf.consec val phase
    refine ⟨⟨(2+(j+1))+(2*k+79),(2+(j+1))+(2*k+95),?_⟩,⟨_,_,fl.trans du.symm⟩⟩
    rw [Function.iterate_add_apply (m:=2+(j+1)) (n:=2*k+79),Function.iterate_add_apply (m:=2+(j+1)) (n:=2*k+95),bl,fu]
    change shortcutStep^[2+(j+1)] (2+27*Y)=shortcutStep^[2+(j+1)] (1+27*Y)
    rw [show 2+27*Y=(1+27*Y)+1 by omega];exact join.symm
#print axioms links
end CollatzConjecture.WalletHardChainLinks
