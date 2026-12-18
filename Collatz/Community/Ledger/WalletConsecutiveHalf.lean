import Collatz.Community.Ledger.WalletUpperSharpSpine
open Function
namespace CollatzConjecture.WalletConsecutiveHalf
open private signedFive_adaptive_odd_run from Collatz.Ledger.SignedFiveAdaptive
theorem consec {n j u v : ℕ} (eq : n+2=2^(j+1)*u) (phase : 3^j*u=4*v+3) :
    shortcutStep^[2+(j+1)] n=shortcutStep^[2+(j+1)] (n+1) :=by
  have pu : 0<u :=by by_contra! bad;rw [show u=0 by omega,Nat.mul_zero] at phase;omega
  have pp : 0<2^j*u:=Nat.mul_pos (Nat.two_pow_pos _) pu
  have n0 : n=2*(2^j*u-1) :=by rw [pow_succ,show 2^j*2*u=2*(2^j*u) by ring] at eq;omega
  have t : shortcutStep n=2^j*u-1 :=by
    rw [n0,shortcutStep,ite_eq_left (show Even (2*(2^j*u-1)) from ⟨2^j*u-1,by omega⟩)];omega
  have plus : n+1=2^(j+1)*u-1 :=by omega
  have l : shortcutStep^[j+1] n=2+2^2*v :=by
    rw [Function.iterate_succ_apply,t,signedFive_adaptive_odd_run _ _ pu,phase];omega
  have r : shortcutStep^[j+1] (n+1)=8+2^2*(3*v) :=by
    rw [plus,signedFive_adaptive_odd_run _ _ pu,pow_succ,show 3^j*3*u=3*(3^j*u) by ring,phase];omega
  rw [Function.iterate_add_apply (m:=2) (n:=j+1) (x:=n),Function.iterate_add_apply (m:=2) (n:=j+1) (x:=n+1),l,r,
    shortcutIterate_add_pow,shortcutIterate_add_pow,show shortcutStep^[2] 2=2 by decide,
    show shortcutStep^[2] 8=2 by decide,show shortcutSlope 2 2=3 by decide,show shortcutSlope 2 8=1 by decide]
  omega
#print axioms consec
end CollatzConjecture.WalletConsecutiveHalf
