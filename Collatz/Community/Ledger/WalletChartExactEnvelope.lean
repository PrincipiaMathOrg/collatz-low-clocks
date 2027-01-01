import Collatz.Community.Ledger.WalletChartSignedReplay
namespace CollatzConjecture.WalletChartExactEnvelope
open WalletChartNaturalPorts (owner slope genuine forward owner_eq)
open WalletChartNaturalPrice (start Match entrance D W)
open WalletCriticalSampleCheck (Row A S axis)
open WalletPumpedContacts (clock value)
open WalletPositiveFareFloor (Path numer)
open WalletLadderWords (C up)
local notation "T" => shortcutStep
def Point (z:Row) (b:Bool) (j h g R:ℕ):Prop:=
  2^g*D*2^j*(owner z b R+1)≤(W*axis z R)*(3^19*3^h)
theorem pay {z b j h R u g}
    (p:Path j h ((3199029554:ℤ)+3^19*(u:ℕ)) ((owner z b R:ℤ)+1)) (fit:Point z b j h g R):
    2^g*C u<W*axis z R:=by
  have affine:3^h*(3199029554+3^19*u)≤2^j*(owner z b R+1):=by exact_mod_cast numer p
  have left:3^19*C u<D*(3199029554+3^19*u):=by unfold D C;omega
  have step:(2^g*C u)*(3^19*3^h)<(W*axis z R)*(3^19*3^h):=by
    calc
      _=(2^g*3^h)*(3^19*C u):=by ring
      _<(2^g*3^h)*(D*(3199029554+3^19*u)):=Nat.mul_lt_mul_of_pos_left left (by positivity)
      _=(2^g*D)*(3^h*(3199029554+3^19*u)):=by ring
      _≤(2^g*D)*(2^j*(owner z b R+1)):=Nat.mul_le_mul_left _ affine
      _=2^g*D*2^j*(owner z b R+1):=by ring
      _≤_:=fit
  exact Nat.lt_of_mul_lt_mul_right step
def top : ℕ:=5471934900862976
def bottom : ℕ:=5471934897717027
theorem worst (z:Row) (b:Bool) (R:ℕ):
    bottom*S z*(owner z b R+1)≤top*slope z b*axis z R:=by
  have base:bottom*S z*(WalletChartNaturalPorts.intercept z b+1)≤top*slope z b*A z:=by cases z <;> cases b <;> decide +kernel
  have inc:bottom*S z*slope z b≤top*slope z b*S z:=by cases z <;> cases b <;> decide +kernel
  have step:=Nat.mul_le_mul_right R inc
  unfold owner axis;linear_combination base+step
theorem from_slope {z b j h g R}
    (gap:top*(2^g*D*slope z b*2^j)≤bottom*(W*S z*3^19*3^h)):Point z b j h g R:=by
  have pos:0<top*slope z b:=by cases z <;> cases b <;> decide
  apply Nat.le_of_mul_le_mul_left _ pos
  change (top*slope z b)*(2^g*D*2^j*(owner z b R+1))≤(top*slope z b)*((W*axis z R)*(3^19*3^h))
  calc
    _=(top*(2^g*D*slope z b*2^j))*(owner z b R+1):=by ring
    _≤(bottom*(W*S z*3^19*3^h))*(owner z b R+1):=Nat.mul_le_mul_right _ gap
    _=(W*3^19*3^h)*(bottom*S z*(owner z b R+1)):=by ring
    _≤(W*3^19*3^h)*(top*slope z b*axis z R):=Nat.mul_le_mul_left _ (worst z b R)
    _=_:=by ring
#print axioms pay
#print axioms from_slope
end CollatzConjecture.WalletChartExactEnvelope
