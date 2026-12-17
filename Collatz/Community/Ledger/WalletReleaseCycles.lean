import Collatz.Community.Ledger.WalletSignedNativeKernel
namespace CollatzConjecture.WalletReleaseCycles
open WalletSignedNativeKernel (f mu lift cast_iter)
local notation "T" =>shortcutStep
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem periodic {y : ℤ} {p q : ℕ} (ret : f^[p] y=y) (gain : mu p y=3^q)
    (r : ℕ) (u : ℤ) : f^[p*r] (y+2^(p*r)*u)=y+3^(q*r)*u :=by
  induction r generalizing u with
  | zero =>simp
  | succ r ih =>
    rw [Nat.mul_succ,pow_add,show y+(2:ℤ)^(p*r)*2^p*u=y+2^p*(2^(p*r)*u) by ring,
        Function.iterate_add_apply,lift,ret,gain]
    push_cast
    rw [show (3:ℤ)^q*(2^(p*r)*u)=2^(p*r)*(3^q*u) by ring,ih,Nat.mul_succ,pow_add]
    ring

def Fits (x y : ℤ) (k d r : ℕ) : Bool :=
  decide (r<2^d ∧ f^[d] (x+3^9*(r:ℤ))=f^[d] (y+3^k*(r:ℤ)) ∧
  3^9*mu d (x+3^9*(r:ℤ))=3^k*mu d (y+3^k*(r:ℤ)))

theorem fits {x y : ℤ} {k d r w : ℕ} (ok : Fits x y k d r=true) (rem : w%2^d=r) :
    f^[d] (x+3^9*(w:ℤ))=f^[d] (y+3^k*(w:ℤ)) :=by
  obtain ⟨_,atR,mul⟩:=of_decide_eq_true ok
  have h : (w:ℤ)=r+2^d*((w/2^d:ℕ):ℤ) :=by exact_mod_cast (show w=r+2^d*(w/2^d) by rw [←rem,Nat.mod_add_div])
  rw [h,show x+3^9*((r:ℤ)+2^d*(w/2^d:ℕ))=(x+3^9*r)+2^d*(3^9*(w/2^d:ℕ)) by ring,
    show y+3^k*((r:ℤ)+2^d*(w/2^d:ℕ))=(y+3^k*r)+2^d*(3^k*(w/2^d:ℕ)) by ring,lift,lift,atR]
  have m : (3:ℤ)^9*(mu d (x+3^9*(r:ℤ)):ℤ)=3^k*(mu d (y+3^k*(r:ℤ)):ℤ) :=by exact_mod_cast mul
  linear_combination ((w/2^d:ℕ):ℤ)*m

theorem contact {X N J W p q r k d s : ℕ} {x y u : ℤ}
    (source : (T^[J] X:ℤ)=x+3^9*(W:ℤ)) (receiver : (N:ℤ)=y+2^(p*r)*u)
    (ret : f^[p] y=y) (gain : mu p y=3^q)
    (paid : (3:ℤ)^(q*r)*u=3^k*(W:ℤ)) (ok : Fits x y k d s=true) (rem : W%2^d=s) :
    T^[d+J] X=T^[d+p*r] N :=by
  apply Int.ofNat_inj.mp
  rw [Function.iterate_add_apply,cast_iter,source,cast_iter,Function.iterate_add_apply,receiver,periodic ret gain,paid]
  exact fits ok rem

#print axioms contact
end CollatzConjecture.WalletReleaseCycles
