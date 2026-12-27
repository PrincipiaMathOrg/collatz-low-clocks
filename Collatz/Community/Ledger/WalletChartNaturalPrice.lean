import Collatz.Community.Ledger.WalletChartNaturalPorts
namespace CollatzConjecture.WalletChartNaturalPrice
open WalletChartNaturalPorts (intercept slope owner owner_eq genuine forward)
open WalletPositiveFareFloor (Path numer)
open WalletCriticalSampleCheck (Row A S axis)
open WalletPumpedContacts (clock value)
open WalletLadderWords (C up)
local notation "T" => shortcutStep
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
def W:ℕ:=2^30
def D:ℕ:=61917364224
def start (b:Bool) (u:ℕ):ℕ:=if b then 2332092543641+3^25*u else 3199029553+3^19*u
theorem entrance (b:Bool) (u:ℕ):T^[20] (value b (C u))=start b u:=by
  have form:C u=C 0+2^20*(3^10*u):=by unfold C;ring
  rw [form]
  cases b
  · change T^[20] (C 0+2^20*(3^10*u))=_
    rw [WalletDifferentSeeds.lift (z:=3199029553) (by decide +kernel) (o:=9) (by decide +kernel)]
    simp [start];ring
  · change T^[20] (up (C 0+2^20*(3^10*u)))=_
    rw [WalletDifferentSeeds.up_add _ _ (by decide),
      show 9*(2^20*(3^10*u))=2^20*(3^12*u) by ring,
      WalletDifferentSeeds.lift (z:=2332092543641) (by decide +kernel) (o:=13) (by decide +kernel)]
    simp [start];ring
def Fee (z:Row) (b:Bool) (j h g:ℕ):Prop:=
  2^g*D*slope z b*2^j ≤ (W-1)*S z*3^19*3^h
theorem error (z:Row) (b:Bool) (R:ℕ):
    (W-1)*S z*(owner z b R+1) ≤ W*slope z b*axis z R:=by
  have base:(W-1)*S z*(intercept z b+1) ≤ W*slope z b*A z:=by cases z <;> cases b <;> decide +kernel
  have inc:(W-1)*S z*slope z b≤W*slope z b*S z:=by cases z <;> cases b <;> decide +kernel
  have step:=Nat.mul_le_mul_right R inc
  unfold owner axis;linear_combination base+step
theorem price {z b j h R u g}
    (p:Path j h ((3199029554:ℤ)+3^19*(u:ℕ)) ((owner z b R:ℤ)+1)) (fit:Fee z b j h g):
    2^g*C u<W*axis z R:=by
  have affine:3^h*(3199029554+3^19*u)≤2^j*(owner z b R+1):=by exact_mod_cast numer p
  have left:3^19*C u<D*(3199029554+3^19*u):=by unfold D C;omega
  have arrow:3^h*(3^19*C u)<D*(2^j*(owner z b R+1)):=by
    calc
      _<3^h*(D*(3199029554+3^19*u)):=Nat.mul_lt_mul_of_pos_left left (by positivity)
      _=D*(3^h*(3199029554+3^19*u)):=by ring
      _≤_:=Nat.mul_le_mul_left _ affine
  have small:(slope z b*3^19*3^h)*(2^g*C u)<(slope z b*3^19*3^h)*(W*axis z R):=by
    calc
      _=(2^g*slope z b)*(3^h*(3^19*C u)):=by ring
      _<(2^g*slope z b)*(D*(2^j*(owner z b R+1))):=by
        apply Nat.mul_lt_mul_of_pos_left arrow
        have pos:0<slope z b:=by cases z <;> cases b <;> decide
        positivity
      _=(2^g*D*slope z b*2^j)*(owner z b R+1):=by ring
      _≤((W-1)*S z*3^19*3^h)*(owner z b R+1):=Nat.mul_le_mul_right _ fit
      _=(3^19*3^h)*((W-1)*S z*(owner z b R+1)):=by ring
      _≤(3^19*3^h)*(W*slope z b*axis z R):=Nat.mul_le_mul_left _ (error z b R)
      _=_:=by ring
  exact Nat.lt_of_mul_lt_mul_left small
def Match (z:Row) (b:Bool) (R j h k:ℕ) (n:ℤ):Prop:=
  Path j h (3199029554+3^19*n) ((owner z b R:ℤ)+1) ∧
  Path j k (2332092543642+3^25*n) ((owner z (!b) R:ℤ)+1)
theorem realization {z b R j h k g n} (m:Match z b R j h k n) (fit:Fee z b j h g):
    ∃u:ℕ,(u:ℤ)=n ∧ 2^g*C u<W*axis z R ∧
    T^[20+j] (C u)=T^[clock z] (value b (axis z R)) ∧
    T^[20+j] (up (C u))=T^[clock z] (value (!b) (axis z R)):=by
  have pos:=genuine m.1
  lift n to ℕ using pos
  refine ⟨n,rfl,price m.1 fit,?_,?_⟩
  · have lo:Path j h ((start false n:ℤ)+1) ((owner z b R:ℤ)+1):=by
      rw [show (start false n:ℤ)+1=3199029554+3^19*(n:ℤ) by simp [start];ring]
      exact m.1
    have eq:=forward lo
    rw [Nat.add_comm,Function.iterate_add_apply,←show value false (C n)=C n by rfl,entrance,owner_eq]
    omega
  · have hi:Path j k ((start true n:ℤ)+1) ((owner z (!b) R:ℤ)+1):=by
      rw [show (start true n:ℤ)+1=2332092543642+3^25*(n:ℤ) by simp [start];ring]
      exact m.2
    have eq:=forward hi
    rw [Nat.add_comm,Function.iterate_add_apply,←show value true (C n)=up (C n) by rfl,entrance,owner_eq]
    omega
#print axioms price
#print axioms realization
end CollatzConjecture.WalletChartNaturalPrice
