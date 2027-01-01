import Collatz.Community.Ledger.WalletChartSlopeEquality
import Collatz.Community.Ledger.WalletChartSignedReplay
namespace CollatzConjecture.WalletChartCanonicalLift
open WalletChartSlopeEquality (power slope_pow balance)
open WalletChartNaturalPorts (slope owner)
open WalletChartNaturalPrice (W D Match start)
open WalletChartAllMembers (Funded)
open WalletCriticalSampleCheck (S axis)
open WalletPositiveFareFloor (Path)
open WalletLadderWords (C)

theorem extend {z b R j h k u} (p:Match z b R j h k (u:ℕ))
    (eq:power z b+25+k=power z (!b)+19+h) (t:ℕ):
    Match z b (R+3^(19+h)*t) j h k ((u+2^j*(slope z b*t):ℕ):ℤ):=by
  have lo:Path j h ((start false u:ℤ)+1) ((owner z b R:ℤ)+1):=by
    rw [show (start false u:ℤ)+1=3199029554+3^19*(u:ℤ) by simp [start];ring];exact p.1
  have hi:Path j k ((start true u:ℤ)+1) ((owner z (!b) R:ℤ)+1):=by
    rw [show (start true u:ℤ)+1=2332092543642+3^25*(u:ℤ) by simp [start];ring];exact p.2
  have inc:slope z (!b)*3^(19+h)=3^(25+k)*slope z b:=by
    rw [slope_pow,slope_pow,←pow_add,←pow_add]
    congr 1;omega
  push_cast
  apply WalletChartSignedReplay.extrapolate (a:=(slope z b:ℤ)*t) (q:=(3:ℤ)^(19+h)*t) lo hi
  · push_cast;ring
  · rw [pow_add];ring
  · have rel:(slope z (!b):ℤ)*3^(19+h)=(3:ℤ)^(25+k)*(slope z b:ℕ):=by exact_mod_cast inc
    rw [pow_add 3 25 k] at rel
    linear_combination t*rel

theorem saving_per_lift {z b j h k g} (fit:Funded z b j h k g):
    2^g*D*(2^j*slope z b)<W*S z*3^(19+h):=by
  have raw:=fit.1
  change 2^g*D*slope z b*2^j<W*S z*3^19*3^h at raw
  simpa only [pow_add,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using raw

theorem all_later {z b R j h k u g} (p:Match z b R j h k (u:ℕ)) (fit:Funded z b j h k g)
    (debt:W*axis z R≤2^g*C u):∀ t, Match z b (R+3^(19+h)*t) j h k ((u+2^j*(slope z b*t):ℕ):ℤ) ∧
    (2^g*C u<t → 2^g*C (u+2^j*(slope z b*t))<W*axis z (R+3^(19+h)*t)):=by
  intro t
  refine ⟨extend p (balance p fit debt) t,fun large=>?_⟩
  have gain:=Nat.mul_le_mul_right t (Nat.succ_le_of_lt (saving_per_lift fit))
  have cost:2^g*C (u+2^j*(slope z b*t))=2^g*C u+(2^g*D*(2^j*slope z b))*t:=by
    unfold C D;ring
  have raise:W*axis z (R+3^(19+h)*t)=W*axis z R+(W*S z*3^(19+h))*t:=by unfold axis;ring
  rw [cost,raise]
  rw [Nat.succ_mul] at gain;omega

#print axioms extend
#print axioms all_later
end CollatzConjecture.WalletChartCanonicalLift
