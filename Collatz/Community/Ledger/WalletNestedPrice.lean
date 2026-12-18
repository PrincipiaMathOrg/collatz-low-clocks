import Collatz.Community.Ledger.WalletNestedSeed
import Collatz.Community.Ledger.WalletPumpedPhysical
namespace CollatzConjecture.WalletNestedPrice
open WalletNestedSeed (n donor suffix target stride w gain Ball)
open WalletCriticalSampleCheck (Row axis A S)
local notation "T" => shortcutStep
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
theorem ceiling (t:ℕ):donor t<61917364224*2^149*(t+1):=by unfold donor n WalletLadderWords.C;omega
theorem envelope (z:Row) (R:ℕ):
    61917364224*2^149*(target z false R+1) ≤ 2^32*3^89*(2^30*axis z R):=by
  have a:61917364224*2^149*(w z false+1)≤2^32*3^89*(2^30*A z):=by cases z <;> decide +kernel
  have s:61917364224*2^149*stride z false≤2^32*3^89*(2^30*S z):=by cases z <;> decide +kernel
  have step:=Nat.mul_le_mul_right R s
  unfold target axis;linear_combination a+step
theorem affordable (z:Row) (g R:ℕ) (h:Ball z (WalletPumpedPhysical.lengthFor (g+32)) R):
    ∃ t:ℕ,2^g*donor t<2^30*axis z R ∧ ∀b:Bool,
      T^[169+WalletPumpedPhysical.lengthFor (g+32)+suffix z] (WalletPumpedContacts.value b (donor t))=
      T^[WalletPumpedContacts.clock z] (WalletPumpedContacts.value b (axis z R)):=by
  let m:=WalletPumpedPhysical.lengthFor (g+32)
  obtain ⟨t,eq,dyn⟩:=WalletNestedSeed.chart z h
  refine ⟨t,?_,dyn⟩
  have pref:2^(g+32)*2^m≤3^m:=WalletPumpedPhysical.margin _
  have ep:=envelope z R
  have fit:3^(89+m)*(2^g*donor t)<3^(89+m)*(2^30*axis z R):=by
    calc
      _<3^(89+m)*(2^g*(61917364224*2^149*(t+1))):=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (ceiling t) (by positivity)) (by positivity)
      _=2^g*(61917364224*2^149)*(3^(89+m)*(t+1)):=by ring
      _=2^g*2^m*(61917364224*2^149*(target z false R+1)):=by rw [eq];ring
      _≤2^g*2^m*(2^32*3^89*(2^30*axis z R)):=Nat.mul_le_mul_left _ ep
      _=(2^(g+32)*2^m)*(3^89*(2^30*axis z R)):=by rw [pow_add];ring
      _≤3^m*(3^89*(2^30*axis z R)):=Nat.mul_le_mul_right _ pref
      _=_:=by rw [pow_add];ring
  exact Nat.lt_of_mul_lt_mul_left fit
#print axioms affordable
end CollatzConjecture.WalletNestedPrice
