import Collatz.Community.Ledger.WalletChartCanonicalLift
import Collatz.Community.Ledger.WalletChartAccumulation
import Collatz.Community.Ledger.WalletFarClockPhysical
namespace CollatzConjecture.WalletChartPrimitivePeriod
open WalletChartSlopeEquality (power slope_pow balance)
open WalletChartNaturalPorts (slope owner)
open WalletChartNaturalPrice (W D Match start)
open WalletChartAllMembers (Funded)
open WalletCriticalSampleCheck (S axis)
open WalletPositiveFareFloor (Path)
open WalletLadderWords (C)
def period (z:WalletCriticalSampleCheck.Row) (b:Bool) (h:ℕ):ℕ:=3^(19+h-power z b)
def multiplier (z:WalletCriticalSampleCheck.Row) (b:Bool) (h:ℕ):ℕ:=3^(power z b-(19+h))
def spacing:ℕ:=2^54*3^9

theorem scales (z b h):slope z b*period z b h=3^(19+h)*multiplier z b h:=by
  unfold period multiplier
  rw [slope_pow,←pow_add,←pow_add]
  congr 1;omega

theorem translate {z b R j h k u} {R':ℕ} (p:Match z b R j h k (u:ℕ))
    (eq:power z b+25+k=power z (!b)+19+h) (t:ℤ) (coord:(R':ℤ)=R+period z b h*t):
    Match z b R' j h k ((u:ℤ)+2^j*((multiplier z b h:ℤ)*t)):=by
  have lo:Path j h ((start false u:ℤ)+1) ((owner z b R:ℤ)+1):=by
    rw [show (start false u:ℤ)+1=3199029554+3^19*(u:ℤ) by simp [start];ring];exact p.1
  have hi:Path j k ((start true u:ℤ)+1) ((owner z (!b) R:ℤ)+1):=by
    rw [show (start true u:ℤ)+1=2332092543642+3^25*(u:ℤ) by simp [start];ring];exact p.2
  have sc1:slope z b*period z b h=3^h*(3^19*multiplier z b h):=by rw [scales,pow_add];ring
  have sc2:slope z (!b)*period z b h=3^k*(3^25*multiplier z b h):=by
    unfold period multiplier
    rw [slope_pow,←Nat.mul_assoc,←pow_add,←pow_add,←pow_add]
    congr 1;omega
  apply WalletChartSignedReplay.extrapolate lo hi coord
  · have q:(slope z b:ℤ)*period z b h=3^h*(3^19*(multiplier z b h:ℤ)):=by exact_mod_cast sc1
    linear_combination t*q
  · have q:(slope z (!b):ℤ)*period z b h=3^k*(3^25*(multiplier z b h:ℤ)):=by exact_mod_cast sc2
    linear_combination t*q

theorem spread {z b j h k g} (fit:Funded z b j h k g) (clock:54≤j):
    2^g*D*2^j*multiplier z b h+spacing ≤ W*S z*period z b h:=by
  have pos:0<slope z b:=by cases z <;> cases b <;> decide
  have mp:0 < multiplier z b h:=by unfold multiplier;positivity
  have raw:=fit.1
  change 2^g*D*slope z b*2^j<W*S z*3^19*3^h at raw
  have strict:(2^g*D*2^j*multiplier z b h)*slope z b < (W*S z*period z b h)*slope z b:=by
    calc
      _=(2^g*D*slope z b*2^j)*multiplier z b h:=by ring
      _<(W*S z*3^19*3^h)*multiplier z b h:=Nat.mul_lt_mul_of_pos_right raw mp
      _=W*S z*(3^(19+h)*multiplier z b h):=by rw [pow_add];ring
      _=_:=by rw [←scales];ring
  have diff:=Nat.lt_of_mul_lt_mul_right strict
  have db:spacing∣W*S z*period z b h:=dvd_mul_of_dvd_left (by cases z <;> decide:spacing∣W*S z) _
  obtain ⟨a,ap⟩:=db
  have ds:spacing∣2^g*D*2^j*multiplier z b h:=by
    obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le clock
    refine ⟨2^g*3145728*2^v*multiplier z b h,?_⟩
    unfold D spacing;rw [pow_add];ring
  obtain ⟨e,ep⟩:=ds
  rw [ep,ap] at diff ⊢
  have le:=Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left diff)
  simpa only [Nat.mul_succ] using Nat.mul_le_mul_left spacing le

theorem first {z b R j h k u g} (p:Match z b R j h k (u:ℕ)) (fit:Funded z b j h k g)
    (debt:W*axis z R≤2^g*C u):R<period z b h:=by
  by_contra! prev
  have eq:=balance p fit debt
  obtain ⟨d,old⟩:=Nat.exists_eq_add_of_le debt
  have gsmall: g<7:=(WalletChartFaultTables.digits (WalletChartAllMembers.fault p fit old)).1
  have clock:54≤j:=by
    by_contra! short
    exact debt.not_gt (WalletFarClockPhysical.affordable p.1 fit.1 (Or.inr (by omega)))
  let R':=R-period z b h
  have re:R=R'+period z b h:=by dsimp [R'];omega
  have coord:(R':ℤ)=(R:ℤ)+(period z b h:ℤ)*(-1):=by omega
  have prior:=translate p eq (-1) coord
  have nu:=WalletChartNaturalPorts.genuine prior.1
  let u':=u-2^j*multiplier z b h
  have ze:(2:ℤ)^j*((multiplier z b h:ℤ)*(-1)) = -((2^j*multiplier z b h:ℕ):ℤ):=by push_cast;ring
  rw [ze] at nu
  have le:2^j*multiplier z b h≤u:=by exact_mod_cast (show ((2^j*multiplier z b h:ℕ):ℤ)≤(u:ℤ) by omega)
  have ue:u=u'+2^j*multiplier z b h:=by dsimp [u'];omega
  have raw:((u':ℕ):ℤ)=(u:ℤ)+2^j*((multiplier z b h:ℤ)*(-1)):=by
    rw [ze]
    omega
  rw [←raw] at prior
  have grow:=spread fit clock
  have big:W*axis z R'+spacing≤2^g*C u':=by
    have lhs:W*axis z R=W*axis z R'+W*S z*period z b h:=by nth_rw 1 [re];unfold axis;ring
    have rhs:2^g*C u=2^g*C u'+2^g*D*2^j*multiplier z b h:=by nth_rw 1 [ue];unfold D C;ring
    omega
  obtain ⟨delta,de⟩:=Nat.exists_eq_add_of_le (show W*axis z R'≤2^g*C u' by omega)
  have cap:=WalletChartAccumulation.small_delta (WalletChartAllMembers.fault prior fit de)
  unfold spacing at big;omega

#print axioms translate
#print axioms spread
#print axioms first
end CollatzConjecture.WalletChartPrimitivePeriod
