import Collatz.Community.Ledger.WalletStatic101Base
import Collatz.Community.Ledger.WalletStatic101Words
namespace CollatzConjecture.WalletStatic101
open WalletWholeCalledExit (Y O)
open WalletMatchedCycles (follow)
local notation "T" => shortcutStep
set_option exponentiation.threshold 1500
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

private theorem cancel_lower {u n:ℕ} (h:(1350851717672992089:ℤ)*n=
    1350851717672992089+3^120*(u:ℤ)) : n=1+3^82*u :=by
  have out : (n:ℤ)=1+3^82*(u:ℤ):=by norm_num at h ⊢;linarith only [h]
  exact_mod_cast out

private theorem cancel_upper {u n t:ℕ} (h:(150094635296999121:ℤ)*n=
    -150094635296999121+3^(174+t)*(u:ℤ)) : n+1=3^(138+t)*u :=by
  have out : (n:ℤ)+1=3^(138+t)*(u:ℤ):=by
    rw [pow_add] at h ⊢
    norm_num at h ⊢
    linarith only [h]
  exact_mod_cast out

private theorem lower_calc {n W:ℕ} (f:3^38*n+93854732302310502227383550=2^257*W) :
    T^[257] n=1+3^82*W :=by
  have fc : (1350851717672992089:ℤ)*(n:ℕ)+93854732302310502227383550=2^257*(W:ℤ) :=by exact_mod_cast f
  have start : (1350851717672992089:ℤ)*(n:ℕ)= -93854732302310502227383550+2^257*(W:ℤ) :=by linarith only [fc]
  have a:=WalletScaledSignedLift.physical (q:=1350851717672992089) (n:=n) (j:=257) (by decide +kernel) start
  norm_num only [Nat.cast_ofNat] at a
  rw [lower_word] at a
  exact cancel_lower a

theorem lower {U W:ℕ} (pos:0<U) (shell:3^130*U=5+2^240*W) :
    T^[257] (C U)=1+3^82*W :=lower_calc (form pos shell)

private theorem upper_affine {n V t:ℕ} (pos:0<n)
    (start:1350851717672992089*n+93854732302310502227383550=2^(257+t)*V) :
    (150094635296999121:ℤ)*(9*n-1:ℕ)= -93854732452405137524382671+2^(257+t)*(V:ℤ) :=by
  have eq : (1350851717672992089:ℤ)*n+93854732302310502227383550=2^(257+t)*(V:ℤ) :=by exact_mod_cast start
  rw [Nat.cast_sub (by omega : 1≤9*n)]
  push_cast
  linarith only [eq]

theorem upper_input {U V t:ℕ} (pos:0<U) (shell:3^130*U=5+2^(240+t)*V) :
    (150094635296999121:ℤ)*(9*C U-1:ℕ)= -93854732452405137524382671+2^(257+t)*(V:ℤ) :=by
  apply upper_affine (Nat.lt_of_lt_of_le (by decide : 0<217176274) (Nat.le_add_right _ _))
  have sh : 3^130*U=5+2^240*(2^t*V) :=by simpa only [pow_add,Nat.mul_assoc] using shell
  calc
    _=2^257*(2^t*V) :=form pos sh
    _=2^(257+t)*V :=by rw [pow_add,Nat.mul_assoc]

theorem upper {U V t:ℕ} (pos:0<U) (shell:3^130*U=5+2^(240+t)*V) :
    T^[257+t] (9*C U-1)+1=3^(138+t)*V :=by
  have a:=WalletScaledSignedLift.physical (q:=150094635296999121) (n:=9*C U-1) (j:=257+t) (by decide +kernel) (upper_input pos shell)
  norm_num only [Nat.cast_ofNat] at a
  rw [upper_word] at a
  exact cancel_upper a


#print axioms upper
#print axioms lower

end CollatzConjecture.WalletStatic101
