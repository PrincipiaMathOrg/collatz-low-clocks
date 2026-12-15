import Collatz.Community.Ledger.WalletHardChainBase
import Collatz.Community.Ledger.WalletConsecutiveHalf
namespace CollatzConjecture.WalletHardChainWords
open Lower16DutyEndpoints (b)
open WalletHardSharpSpine (Head)
open WalletHardChainBase (other)
open WalletHardDonorBase (donor)
open private cycle from Collatz.Community.Ledger.WalletUpperSharpSpine
open private digit from Collatz.Community.Ledger.WalletHardDonorWords
set_option maxHeartbeats 300000
private theorem cyc2 (j : ℕ) : shortcutStep^[2*j] 2=2 ∧ shortcutSlope (2*j) 2=3^j :=by
  induction j with
  | zero=>simp [shortcutSlope]
  | succ j ih=>
    constructor
    · rw [show 2*(j+1)=2+2*j by omega,Function.iterate_add_apply,ih.1];decide
    · rw [show 2*(j+1)=2+2*j by omega,shortcutSlope_add,show shortcutStep^[2] 2=2 by decide,
        show shortcutSlope 2 2=3 by decide,ih.2,pow_succ];ring
theorem even_shapes {k t w : ℕ} (head : Head (28+2*k) t w) : let Y:=3^(k+7)*w
    shortcutStep^[2*k+94] (other t)=1+Y ∧ shortcutStep^[2*k+94] (9*other t-1)=2+81*Y :=by
  obtain ⟨l,u⟩:=WalletHardChainBase.at28 (digit head)
  dsimp only
  rw [Function.iterate_add_apply (m:=2*k) (n:=94) (x:=other t),Function.iterate_add_apply (m:=2*k) (n:=94) (x:=9*other t-1),l,u,
    show 1+3^7*(2^(2*k)*w)=1+2^(2*k)*(3^7*w) by ring,show 2+3^11*(2^(2*k)*w)=2+2^(2*k)*(3^11*w) by ring,
    shortcutIterate_add_pow,shortcutIterate_add_pow,(cycle k).1,(cycle k).2,(cyc2 k).1,(cyc2 k).2,pow_add]
  constructor <;> ring
theorem odd_shapes {k t w : ℕ} (head : Head (29+2*k) t w) : let Y:=3^(k+8)*w
    shortcutStep^[2*k+95] (other t)=2+Y ∧ shortcutStep^[2*k+95] (9*other t-1)=1+27*Y :=by
  have prev : Head (28+2*k) t (2*w) :=by
    unfold Head at head ⊢;rw [head,show 29+2*k=(28+2*k)+1 by omega,pow_succ];ring
  obtain ⟨l,u⟩:=even_shapes prev
  dsimp only at l u ⊢
  have odd (x : ℕ) : shortcutStep (1+2*x)=2+3*x :=by
    rw [shortcutStep,ite_eq_right (by rintro ⟨z,hz⟩;omega : ¬Even (1+2*x))];omega
  have even (x : ℕ) : shortcutStep (2+2*x)=1+x :=by
    rw [shortcutStep,ite_eq_left (show Even (2+2*x) from ⟨1+x,by omega⟩)];omega
  rw [show 2*k+95=(2*k+94)+1 by omega,
    Function.iterate_succ_apply' (n:=2*k+94) (x:=other t),Function.iterate_succ_apply' (n:=2*k+94) (x:=9*other t-1),l,u,
    show 1+3^(k+7)*(2*w)=1+2*(3^(k+7)*w) by ring,show 2+81*(3^(k+7)*(2*w))=2+2*(81*(3^(k+7)*w)) by ring,
    odd,even,show k+8=(k+7)+1 by omega,pow_succ]
  constructor <;> ring
theorem even_word {Y : ℕ} (digits : Y%128=35) :
    shortcutStep^[7] (1+27*Y)=shortcutStep^[7] (2+81*Y) :=by
  have eq : Y=35+128*(Y/128) :=by have d:=Nat.mod_add_div Y 128;rw [digits] at d;exact d.symm
  have l : 1+27*Y=946+2^7*(27*(Y/128)) :=by omega
  have u : 2+81*Y=2837+2^7*(81*(Y/128)) :=by omega
  rw [l,u,shortcutIterate_add_pow,shortcutIterate_add_pow,show shortcutStep^[7] 946=200 by decide,show shortcutSlope 7 946=27 by decide,show shortcutStep^[7] 2837=200 by decide,show shortcutSlope 7 2837=9 by decide];ring
#print axioms even_shapes
#print axioms odd_shapes
#print axioms even_word
end CollatzConjecture.WalletHardChainWords
