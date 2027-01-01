import Collatz.Community.Ledger.WalletFixedReleasePorts
namespace CollatzConjecture.WalletGrade3816Dynamics
open WalletMatchedCycles (follow)
open WalletMatchedReturn (periodic)
local notation "T" => shortcutStep
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

theorem upper_signed (t : ℕ) : follow 9 (4+t) (-23)=(-9,2+t) :=by
  simpa using periodic (by decide +kernel : follow 9 4 (-23)=(-9,2))
    (by decide +kernel : follow 9 1 (-9)=(-9,1)) t

theorem lower_even (t : ℕ) : follow 81 (11+2*t) (-14)=(81,6+t) :=by
  simpa using periodic (by decide +kernel : follow 81 11 (-14)=(81,6))
    (by decide +kernel : follow 81 2 81=(81,1)) t

theorem upper {d V t : ℕ} (pos : 0<d) (base : 81*d+14=2^(4+t)*V) :
    T^[4+t] (9*d-1)+1=3^t*V :=by
  have hb:(81:ℤ)*d+14=2^(4+t)*(V:ℤ):=by exact_mod_cast base
  have start:(9:ℤ)*(9*d-1:ℕ)= -23+2^(4+t)*(V:ℤ):=by
    rw [Nat.cast_sub (by omega : 1≤9*d)];push_cast;linarith
  have h:=WalletScaledSignedLift.physical (q:=9) (by decide) start
  norm_num only [Nat.cast_ofNat] at h
  rw [upper_signed,pow_add] at h
  change (9:ℤ)*_ = -9+(9*3^t)*_ at h
  have z : ((T^[4+t] (9*d-1):ℕ):ℤ)+1=3^t*(V:ℤ):=by nlinarith only [h]
  exact_mod_cast z

theorem lowerE {d V t : ℕ} (base : 81*d+14=2^(11+2*t)*V) :
    T^[11+2*t] d=1+3^(2+t)*V :=by
  have hb:(81:ℤ)*d+14=2^(11+2*t)*(V:ℤ):=by exact_mod_cast base
  have start:(81:ℤ)*d= -14+2^(11+2*t)*(V:ℤ):=by linarith
  have h:=WalletScaledSignedLift.physical (q:=81) (by decide) start
  norm_num only [Nat.cast_ofNat] at h
  rw [lower_even,pow_add] at h
  have z : ((T^[11+2*t] d:ℕ):ℤ)=1+3^(2+t)*(V:ℤ):=by
    rw [pow_add];norm_num at h ⊢;nlinarith only [h]
  exact_mod_cast z

#print axioms upper
#print axioms lowerE
end CollatzConjecture.WalletGrade3816Dynamics
