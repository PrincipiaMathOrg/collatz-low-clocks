import Collatz.Community.Ledger.WalletStaticOwnerReference
namespace CollatzConjecture.WalletLeastStaticArms
open WalletMatchedCycles (follow)
open WalletMatchedReturn (periodic)
local notation "T" => shortcutStep
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1500

private theorem first_upper_word (t:ℕ) : follow 1594323 (221+t) (-54653182970356685)=(-1594323,141+t) :=by
  simpa only [one_mul] using periodic
    (by decide +kernel : follow 1594323 221 (-54653182970356685)=(-1594323,141))
    (by decide +kernel : follow 1594323 1 (-1594323)=(-1594323,1)) t

private theorem first_cancel_low {n W:ℕ} (eq:(14348907:ℤ)*n=14348907+3^97*(W:ℤ)) :
    n=1+3^82*W :=by
  have h : (n:ℤ)=1+3^82*(W:ℤ) :=by norm_num at eq ⊢;linarith only [eq]
  exact_mod_cast h

theorem first_lower {c W:ℕ} (eq : 14348907*c+54653182968762362=2^221*W) : T^[221] c=1+3^82*W :=by
  have cast : (14348907:ℤ)*c+54653182968762362=2^221*(W:ℤ) :=by exact_mod_cast eq
  have start : (14348907:ℤ)*c= -54653182968762362+2^221*(W:ℤ) :=by linarith only [cast]
  have proof:=WalletScaledSignedLift.physical (q:=14348907) (n:=c) (j:=221) (by decide +kernel) start
  norm_num only [Nat.cast_ofNat] at proof
  rw [show follow 14348907 221 (-54653182968762362)=(14348907,97) by decide +kernel] at proof
  exact first_cancel_low proof

private theorem first_cancel_up {n V t:ℕ} (eq:(1594323:ℤ)*n= -1594323+3^(141+t)*(V:ℤ)) :
    n+1=3^(128+t)*V :=by
  have h : (n:ℤ)+1=3^(128+t)*(V:ℤ) :=by
    rw [pow_add] at eq ⊢
    norm_num at eq ⊢
    linarith only [eq]
  exact_mod_cast h

theorem first_upper {c V t:ℕ} (pos:0<c) (eq : 14348907*c+54653182968762362=2^(221+t)*V) :
    T^[221+t] (9*c-1)+1=3^(128+t)*V :=by
  have cast : (14348907:ℤ)*c+54653182968762362=2^(221+t)*(V:ℤ) :=by exact_mod_cast eq
  have start : (1594323:ℤ)*(9*c-1:ℕ)= -54653182970356685+2^(221+t)*(V:ℤ) :=by
    rw [Nat.cast_sub (by omega : 1≤9*c)];push_cast;linarith only [cast]
  have proof:=WalletScaledSignedLift.physical (q:=1594323) (n:=9*c-1) (j:=221+t) (by decide +kernel) start
  norm_num only [Nat.cast_ofNat] at proof
  rw [first_upper_word] at proof
  exact first_cancel_up proof
#print axioms first_lower
#print axioms first_upper

private theorem unit_upper_word (t:ℕ) : follow 4782969 (249+t) (-9745786751631027863114183)=(-4782969,121+t) :=by
  simpa only [one_mul] using periodic
    (by decide +kernel : follow 4782969 249 (-9745786751631027863114183)=(-4782969,121))
    (by decide +kernel : follow 4782969 1 (-4782969)=(-4782969,1)) t

private theorem unit_cancel_low {n W:ℕ} (eq:(43046721:ℤ)*n=43046721+3^98*(W:ℤ)) :
    n=1+3^82*W :=by
  have h : (n:ℤ)=1+3^82*(W:ℤ) :=by norm_num at eq ⊢;linarith only [eq]
  exact_mod_cast h

theorem unit_lower {c W:ℕ} (eq : 43046721*c+9745786751631027858331214=2^249*W) : T^[249] c=1+3^82*W :=by
  have cast : (43046721:ℤ)*c+9745786751631027858331214=2^249*(W:ℤ) :=by exact_mod_cast eq
  have start : (43046721:ℤ)*c= -9745786751631027858331214+2^249*(W:ℤ) :=by linarith only [cast]
  have proof:=WalletScaledSignedLift.physical (q:=43046721) (n:=c) (j:=249) (by decide +kernel) start
  norm_num only [Nat.cast_ofNat] at proof
  rw [show follow 43046721 249 (-9745786751631027858331214)=(43046721,98) by decide +kernel] at proof
  exact unit_cancel_low proof

private theorem unit_cancel_up {n V t:ℕ} (eq:(4782969:ℤ)*n= -4782969+3^(121+t)*(V:ℤ)) :
    n+1=3^(107+t)*V :=by
  have h : (n:ℤ)+1=3^(107+t)*(V:ℤ) :=by
    rw [pow_add] at eq ⊢
    norm_num at eq ⊢
    linarith only [eq]
  exact_mod_cast h

theorem unit_upper {c V t:ℕ} (pos:0<c) (eq : 43046721*c+9745786751631027858331214=2^(249+t)*V) :
    T^[249+t] (9*c-1)+1=3^(107+t)*V :=by
  have cast : (43046721:ℤ)*c+9745786751631027858331214=2^(249+t)*(V:ℤ) :=by exact_mod_cast eq
  have start : (4782969:ℤ)*(9*c-1:ℕ)= -9745786751631027863114183+2^(249+t)*(V:ℤ) :=by
    rw [Nat.cast_sub (by omega : 1≤9*c)];push_cast;linarith only [cast]
  have proof:=WalletScaledSignedLift.physical (q:=4782969) (n:=9*c-1) (j:=249+t) (by decide +kernel) start
  norm_num only [Nat.cast_ofNat] at proof
  rw [unit_upper_word] at proof
  exact unit_cancel_up proof
#print axioms unit_lower
#print axioms unit_upper
end CollatzConjecture.WalletLeastStaticArms
