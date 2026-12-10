import Collatz.Community.Ledger.TriplingMinusEightReceiver

namespace CollatzConjecture.TriplingReceiverLadders
open TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute
set_option maxRecDepth 100000

private def firstPermit (x : Form) : Bool := decide (x=(1179640,1179648))
private theorem one_prefix_checked :
    follow firstPermit (65535,65536)
      (digits "OODDDGOOOHHOOHHH") = some (2519407,2519424) := by
  decide +kernel

private theorem seventeen_prefix_checked :
    follow (fun _ => false) (262127,262144)
      (digits "OOOOHOOOHHH") = some (279919,279936) := by
  decide +kernel

/-- Every binary height at least sixteen around -1. Both actual helper prices
are below the SAME original parent. The universal receiver and merger are
imported, not re-certified. No particular class list or interval is assumed. -/
theorem minus_one_return {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (j : ℕ)
    (first_paid : V (1179640+1179648*j) < V B)
    (receiver_paid : V (1259704+1259712*j) < V B) :
    P (65535+65536*j) ↔ P (4095+4096*j) := by
  have gate : ∀ c : Form, 0<value c j → value c j%9=1 → firstPermit c=true →
      (P (value c j) ↔ P (9*value c j-1)) := by
    intro c positive admitted allowed
    have eq : c=(1179640,1179648) := by
      simpa only [firstPermit, decide_eq_true_eq] using allowed
    subst c
    exact below (1179640+1179648*j) (by omega) (by omega) first_paid
  have pre := walk_label hp gate (digits "OODDDGOOOHHOOHHH")
    (65535,65536) (2519407,2519424) one_prefix_checked
  change P (65535+65536*j) ↔ P (2519407+2519424*j) at pre
  have helper : 8*(3^9*(8*(j+1)))-8=1259704+1259712*j := by
    have total : 8*(3^9*(8*(j+1)))=(1259704+1259712*j)+8 := by ring
    rw [total, Nat.add_sub_cancel]
  have src : 16*(3^9*(8*(j+1)))-17=2519407+2519424*j := by
    have total : 16*(3^9*(8*(j+1)))=(2519407+2519424*j)+17 := by ring
    rw [total, Nat.add_sub_cancel]
  have dst : 2^9*(8*(j+1))-1=4095+4096*j := by
    have total : 2^9*(8*(j+1))=(4095+4096*j)+1 := by ring
    rw [total, Nat.add_sub_cancel]
  have drain := TriplingMinusEightReceiver.power_return hp below
    9 (8*(j+1)) (by omega) (by omega) (dvd_mul_right 8 (j+1))
    (by simpa only [helper] using receiver_paid)
  rw [src,dst] at drain
  exact pre.trans drain

/-- Every binary height at least eighteen around -17. One ordinary cycle feeds
the universal receiver. The actual helper price and original Below are explicit;
all ternary cofactors and all compatible caller ranks are included. -/
theorem minus_seventeen_return {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (j : ℕ)
    (receiver_paid : V (139960+139968*j) < V B) :
    P (262127+262144*j) ↔ P (1023+1024*j) := by
  have gate : ∀ c : Form, 0<value c j → value c j%9=1 → false=true →
      (P (value c j) ↔ P (9*value c j-1)) := by
    intro c positive admitted impossible
    contradiction
  have pre := walk_label hp (afford:=fun _ => false) gate (digits "OOOOHOOOHHH")
    (262127,262144) (279919,279936) seventeen_prefix_checked
  change P (262127+262144*j) ↔ P (279919+279936*j) at pre
  have helper : 8*(3^7*(8*(j+1)))-8=139960+139968*j := by
    have total : 8*(3^7*(8*(j+1)))=(139960+139968*j)+8 := by ring
    rw [total, Nat.add_sub_cancel]
  have src : 16*(3^7*(8*(j+1)))-17=279919+279936*j := by
    have total : 16*(3^7*(8*(j+1)))=(279919+279936*j)+17 := by ring
    rw [total, Nat.add_sub_cancel]
  have dst : 2^7*(8*(j+1))-1=1023+1024*j := by
    have total : 2^7*(8*(j+1))=(1023+1024*j)+1 := by ring
    rw [total, Nat.add_sub_cancel]
  have drain := TriplingMinusEightReceiver.power_return hp below
    7 (8*(j+1)) (by omega) (by omega) (dvd_mul_right 8 (j+1))
    (by simpa only [helper] using receiver_paid)
  rw [src,dst] at drain
  exact pre.trans drain

#print axioms minus_one_return
#print axioms minus_seventeen_return
end CollatzConjecture.TriplingReceiverLadders
