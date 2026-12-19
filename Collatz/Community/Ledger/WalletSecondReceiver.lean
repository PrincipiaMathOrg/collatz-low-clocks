import Collatz.Community.Ledger.WalletSecondBook
namespace CollatzConjecture.WalletSecondReceiver
open WalletMatchedCycles (follow)
open WalletMatchedReturn (periodic)
open WalletScaledSignedLift (physical)
open WalletSignedNativeKernel (f Fits apply_fit cast_iter)
local notation "T" => shortcutStep
set_option maxRecDepth 10000
set_option maxHeartbeats 600000

theorem common {h K w H n W : ℕ} {s : ℤ} {wait gain : ℕ}
    (ready : wait≤K) (enough : h≤gain+(K-wait))
    (od : Odd (3^h:ℕ))
    (start : ((3^h:ℕ):ℤ)*(T^[H] n)=s+2^K*(W:ℤ))
    (arrive : follow (3^h) wait s=(-3^h,gain))
    (stay : follow (3^h) 1 (-3^h)=(-3^h,1))
    (shift : w= gain+(K-wait)-h) :
    (T^[K+H] n:ℤ)= -1+3^w*(W:ℤ) :=by
  have ret:=periodic arrive stay (K-wait)
  simp only [one_mul] at ret
  rw [show wait+(K-wait)=K by omega] at ret
  have dyn:=physical (q:=3^h) (n:=T^[H] n) (j:=K) (x:=s) (u:=(W:ℤ)) od start
  push_cast only [Nat.cast_pow,Nat.cast_ofNat] at dyn
  rw [ret] at dyn
  dsimp only at dyn
  rw [←Function.iterate_add_apply] at dyn
  have gap : gain+(K-wait)=h+w:=by omega
  rw [gap,pow_add] at dyn
  apply mul_left_cancel₀ (show (3:ℤ)^h≠0 by positivity)
  linear_combination dyn

theorem use {a b m K n v j k : ℕ} (source : (T^[j] v:ℤ)= -1+3^m*(a:ℤ))
    (receiver : (T^[k] n:ℤ)= -1+(a:ℤ))
    (hit : Fits (-1) (3^m) b K=true) (rem : a%2^K=b) :
    T^[K+j] v=T^[K+k] n :=by
  have win:=apply_fit hit rem
  apply Int.ofNat_inj.mp
  rw [Function.iterate_add_apply T K j,Function.iterate_add_apply T K k,cast_iter K,cast_iter K,source,receiver]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using win

#print axioms common
#print axioms use
end CollatzConjecture.WalletSecondReceiver
