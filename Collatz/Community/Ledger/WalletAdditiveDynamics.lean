import Collatz.Community.Ledger.WalletFixedReleasePorts
namespace CollatzConjecture.WalletAdditiveDynamics
open WalletMatchedCycles (follow)
open WalletMatchedReturn (periodic)
local notation "T" => shortcutStep
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

theorem upper_signed (t : ℕ) : follow 1162261467 (40+t) (-1481209310597)=(-1162261467,19+t) :=by
  simpa using periodic (by decide +kernel : follow 1162261467 40 (-1481209310597)=(-1162261467,19))
    (by decide +kernel : follow 1162261467 1 (-1162261467)=(-1162261467,1)) t

theorem lower_even (t : ℕ) : follow 10460353203 (47+2*t) (-1480047049130)=(10460353203,23+t) :=by
  simpa using periodic (by decide +kernel : follow 10460353203 47 (-1480047049130)=(10460353203,23))
    (by decide +kernel : follow 10460353203 2 10460353203=(10460353203,1)) t

theorem lower_odd (t : ℕ) : follow 10460353203 (46+2*t) (-1480047049130)=(20920706406,23+t) :=by
  simpa using periodic (by decide +kernel : follow 10460353203 46 (-1480047049130)=(20920706406,23))
    (by decide +kernel : follow 10460353203 2 20920706406=(20920706406,1)) t

theorem upper {d V t : ℕ} (pos : 0<d) (base : 10460353203*d+1480047049130=2^(40+t)*V) :
    T^[40+t] (9*d-1)+1=3^t*V :=by
  have hb:(10460353203:ℤ)*d+1480047049130=2^(40+t)*(V:ℤ):=by exact_mod_cast base
  have start:(1162261467:ℤ)*(9*d-1:ℕ)= -1481209310597+2^(40+t)*(V:ℤ):=by
    rw [Nat.cast_sub (by omega : 1≤9*d)];push_cast;linarith
  have h:=WalletScaledSignedLift.physical (q:=1162261467) (by decide) start
  norm_num only [Nat.cast_ofNat] at h
  rw [upper_signed,pow_add] at h
  change (1162261467:ℤ)*_ = -1162261467+(1162261467*3^t)*_ at h
  have z : ((T^[40+t] (9*d-1):ℕ):ℤ)+1=3^t*(V:ℤ):=by nlinarith only [h]
  exact_mod_cast z

theorem lowerE {d V t : ℕ} (base : 10460353203*d+1480047049130=2^(47+2*t)*V) :
    T^[47+2*t] d=1+3^(2+t)*V :=by
  have hb:(10460353203:ℤ)*d+1480047049130=2^(47+2*t)*(V:ℤ):=by exact_mod_cast base
  have start:(10460353203:ℤ)*d= -1480047049130+2^(47+2*t)*(V:ℤ):=by linarith
  have h:=WalletScaledSignedLift.physical (q:=10460353203) (by decide) start
  norm_num only [Nat.cast_ofNat] at h
  rw [lower_even,pow_add] at h
  have z : ((T^[47+2*t] d:ℕ):ℤ)=1+3^(2+t)*(V:ℤ):=by
    rw [pow_add];norm_num at h ⊢;nlinarith only [h]
  exact_mod_cast z

theorem lowerO {d V t : ℕ} (base : 10460353203*d+1480047049130=2^(46+2*t)*V) :
    T^[46+2*t] d=2+3^(2+t)*V :=by
  have hb:(10460353203:ℤ)*d+1480047049130=2^(46+2*t)*(V:ℤ):=by exact_mod_cast base
  have start:(10460353203:ℤ)*d= -1480047049130+2^(46+2*t)*(V:ℤ):=by linarith
  have h:=WalletScaledSignedLift.physical (q:=10460353203) (by decide) start
  norm_num only [Nat.cast_ofNat] at h
  rw [lower_odd,pow_add] at h
  have z : ((T^[46+2*t] d:ℕ):ℤ)=2+3^(2+t)*(V:ℤ):=by
    rw [pow_add];norm_num at h ⊢;nlinarith only [h]
  exact_mod_cast z
#print axioms upper
#print axioms lowerE
#print axioms lowerO
end CollatzConjecture.WalletAdditiveDynamics
