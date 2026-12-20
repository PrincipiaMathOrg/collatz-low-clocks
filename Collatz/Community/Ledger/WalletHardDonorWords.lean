import Collatz.Community.Ledger.WalletHardDonorBase
import Collatz.Community.Ledger.WalletUpperSharpSpine
namespace CollatzConjecture.WalletHardDonorWords
open WalletHardDonorBase (donor)
open WalletHardSharpSpine (Head a)
open Lower16DutyEndpoints (b)
open private cycle from Collatz.Community.Ledger.WalletUpperSharpSpine
set_option maxHeartbeats 360000
set_option maxRecDepth 18000
private theorem raw (j c s m : ℕ) : shortcutStep^[j] (c+2^j*(s*m))=shortcutStep^[j] c+shortcutSlope j c*(s*m) :=
  shortcutIterate_add_pow j c (s*m)
private theorem digit {k t w : ℕ} (head : Head (28+k) t w) : Head 28 t (2^k*w) :=by
  unfold Head at head ⊢;rw [head,pow_add,Nat.mul_assoc]
theorem even_shapes {k t w : ℕ} (head : Head (28+2*k) t w) : let Y:=3^(k+7)*w
    shortcutStep^[2*k+78] (b t)=1+27*Y ∧ shortcutStep^[2*k+97] (9*donor t-1)=1+Y :=by
  obtain ⟨l,u⟩:=WalletHardDonorBase.joint (digit head)
  have l0 : 1+3^10*(2^(2*k)*w)=1+2^(2*k)*(3^10*w) :=by ring
  have u0 : 1+3^7*(2^(2*k)*w)=1+2^(2*k)*(3^7*w) :=by ring
  dsimp only
  rw [Function.iterate_add_apply (m:=2*k) (n:=78),Function.iterate_add_apply (m:=2*k) (n:=97),l,u,l0,u0,
    shortcutIterate_add_pow,shortcutIterate_add_pow,(cycle k).1,(cycle k).2,pow_add]
  constructor <;> ring
theorem odd_shapes {k t w : ℕ} (head : Head (29+2*k) t w) : let Y:=3^(k+8)*w
    shortcutStep^[2*k+79] (b t)=2+27*Y ∧ shortcutStep^[2*k+98] (9*donor t-1)=2+Y :=by
  have prev : Head (28+2*k) t (2*w) :=by
    unfold Head at head ⊢;rw [head,show 29+2*k=(28+2*k)+1 by omega,pow_succ];ring
  obtain ⟨l,u⟩:=even_shapes prev
  dsimp only at l u ⊢
  have step (x : ℕ) : shortcutStep (1+2*x)=2+3*x :=by
    rw [shortcutStep,ite_eq_right (by rintro ⟨z,hz⟩;omega : ¬Even (1+2*x))];omega
  rw [show 2*k+79=(2*k+78)+1 by omega,show 2*k+98=(2*k+97)+1 by omega,
    Function.iterate_succ_apply' (n:=2*k+78),Function.iterate_succ_apply' (n:=2*k+97),l,u,
    show 1+27*(3^(k+7)*(2*w))=1+2*(27*(3^(k+7)*w)) by ring,
    show 1+3^(k+7)*(2*w)=1+2*(3^(k+7)*w) by ring,step,step,
    show k+8=(k+7)+1 by omega,pow_succ]
  constructor <;> ring

theorem even_word {Y : ℕ} (rem : Y%512=237) :
    shortcutStep^[9] (1+27*Y)=shortcutStep^[9] (1+Y) :=by
  let j:=Y/512
  have sy : Y=237+512*j :=by have e:=Nat.mod_add_div Y 512;rw [rem] at e;exact e.symm
  have l : 1+27*Y=6400+2^9*(27*j) :=by rw [sy];ring
  have u : 1+Y=238+2^9*(1*j) :=by rw [sy];ring
  rw [l,u,raw,raw,show shortcutStep^[9] 6400=38 by decide +kernel,show shortcutStep^[9] 238=38 by decide +kernel,
    show shortcutSlope 9 6400=3 by decide +kernel,show shortcutSlope 9 238=81 by decide +kernel];ring
theorem odd_word {Y : ℕ} (rem : Y%2048=1833) :
    shortcutStep^[11] (2+27*Y)=shortcutStep^[11] (2+Y) :=by
  let j:=Y/2048
  have sy : Y=1833+2048*j :=by have e:=Nat.mod_add_div Y 2048;rw [rem] at e;exact e.symm
  have l : 2+27*Y=49493+2^11*(27*j) :=by rw [sy];ring
  have u : 2+Y=1835+2^11*(1*j) :=by rw [sy];ring
  rw [l,u,raw,raw,show shortcutStep^[11] 49493=218 by decide +kernel,show shortcutStep^[11] 1835=218 by decide +kernel,
    show shortcutSlope 11 49493=9 by decide +kernel,show shortcutSlope 11 1835=243 by decide +kernel];ring
theorem even_contact {k t w : ℕ} (head : Head (28+2*k) t w) (rem : (3^(k+7)*w)%512=237) :
    shortcutStep^[9+(2*k+78)] (b t)=shortcutStep^[9+(2*k+97)] (9*donor t-1) :=by
  obtain ⟨l,u⟩:=even_shapes head
  rw [Function.iterate_add_apply (m:=9) (n:=2*k+78),Function.iterate_add_apply (m:=9) (n:=2*k+97),l,u]
  exact even_word rem
theorem odd_contact {k t w : ℕ} (head : Head (29+2*k) t w) (rem : (3^(k+8)*w)%2048=1833) :
    shortcutStep^[11+(2*k+79)] (b t)=shortcutStep^[11+(2*k+98)] (9*donor t-1) :=by
  obtain ⟨l,u⟩:=odd_shapes head
  rw [Function.iterate_add_apply (m:=11) (n:=2*k+79),Function.iterate_add_apply (m:=11) (n:=2*k+98),l,u]
  exact odd_word rem
#print axioms even_contact
#print axioms odd_contact
end CollatzConjecture.WalletHardDonorWords
