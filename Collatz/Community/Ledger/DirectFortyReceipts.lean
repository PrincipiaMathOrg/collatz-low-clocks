import Collatz.Community.Ledger.DirectInteriorWalletPrice
namespace CollatzConjecture.DirectFortyReceipts
open Function
open ThreeHeightSixGateCertificates (Form value upper endpoint)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314CommonRank (parent)
open FifthBatchPhysical (stock cost)
open DirectInteriorWalletPrice (Mark)
open Row314LocalizedFootprints (LowDonors)
open Row314RepriceLower (DirectImages)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 2048

abbrev buyer (t : ℕ) := 27023769890578+21134460321792*t
abbrev oddHelper (t : ℕ) := 17833634335+13947137604*t
abbrev tOf (v : ℕ) := 1+8*v
abbrev helper (v : ℕ) := 8938342108+31381059609*v
abbrev ix (t : ℕ) := (buyer t-82)/288

private theorem run (f g : Form) (j : ℕ) (pos : 0<f.constant) (fit : 2^j∣f.slope)
    (lo : endpoint f j=g) (hi : endpoint (upper f) j=upper g) (gp : 0<g.constant) (u : ℕ) :
    shortcutStep^[j] (value f u)=value g u ∧
    shortcutStep^[j] (9*value f u-1)=9*value g u-1 := by
  constructor
  · rw [endpoint_value f j u fit,lo]
  · rw [←upper_value f u pos,endpoint_value (upper f) j u (dvd_mul_of_dvd_right fit 9),hi,upper_value g u gp]

theorem first (t : ℕ) : shortcutStep^[28] (buyer t)=oddHelper t ∧
    shortcutStep^[28] (9*buyer t-1)=9*oddHelper t-1 :=
  run ⟨27023769890578,21134460321792⟩ ⟨17833634335,13947137604⟩ 28
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) t

theorem second (v : ℕ) : shortcutStep^[33] (buyer (tOf v))=helper v ∧
    shortcutStep^[33] (9*buyer (tOf v)-1)=9*helper v-1 := by
  have b : buyer (tOf v)=value ⟨48158230212370,169075682574336⟩ v := by
    change 27023769890578+21134460321792*(1+8*v)=48158230212370+169075682574336*v
    ring
  rw [b]
  exact run ⟨48158230212370,169075682574336⟩ ⟨8938342108,31381059609⟩ 33
    (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide) v

theorem physical (v : ℕ) : 0<helper v ∧ helper v%9=1 ∧ 5387*helper v<buyer (tOf v) := by
  unfold helper buyer tOf; omega

theorem buyer_price (extra : ℕ → Prop) (t : ℕ) :
    cost extra (buyer t)=Row314CostedPointed.K*(2^30*buyer t) := by
  classical
  have clear : ¬Mark extra (buyer t) := DirectInteriorWalletPrice.unmarked_chart
    (m:=18345885696) (r:=280260370) (by decide +kernel) (by unfold buyer;omega)
  have fee : stock (buyer t)=2^30*buyer t := shield_stock (by unfold buyer;omega)
    (Row314CarrySixShield.direct (DirectImages.ray40 t))
  exact (Row314CostlyTerminalLift.at_retained clear).trans (congrArg (Row314CostedPointed.K*·) fee)

theorem paid (extra : ℕ → Prop) (v : ℕ) (fit : stock (helper v)<2^30*buyer (tOf v)) :
    Row314CommonRank.Paid (cost extra) (ix (tOf v)) := by
  classical
  obtain ⟨pos,unit,size⟩:=physical v
  have kp : 0<Row314CostedPointed.K := Nat.succ_pos _
  have price : cost extra (helper v)<cost extra (buyer (tOf v)) := by
    rw [buyer_price]
    by_cases hit : Mark extra (helper v)
    · rw [show cost extra (helper v)=helper v from Row314CostlyTerminalLift.at_discount hit]
      exact ((show helper v<buyer (tOf v) by omega).trans_le
        (Nat.le_mul_of_pos_left _ (show 0<2^30 by decide))).trans_le (Nat.le_mul_of_pos_left _ kp)
    rw [show cost extra (helper v)=Row314CostedPointed.K*stock (helper v)
          from Row314CostlyTerminalLift.at_retained hit]
    exact Nat.mul_lt_mul_of_pos_left fit kp
  have src : parent (ix (tOf v))=buyer (tOf v) := by unfold ix parent buyer;omega
  right;right;left
  rw [src]
  obtain ⟨lo,hi⟩ := second v
  exact ⟨helper v,pos,unit,price,⟨33,0,lo⟩,⟨33,0,hi⟩⟩

theorem paid_floor (extra : ℕ → Prop) (v : ℕ) (five : helper v%2304=2098)
    (ordinary : ¬Row314OwnThreeFourFive.Raised (helper v))
    (floor : Row314StratifiedPrice.Floor LowDonors (helper v)) :
    Row314CommonRank.Paid (cost extra) (ix (tOf v)) := by
  apply paid
  rw [DirectInteriorWalletPrice.floor_stock five ordinary floor]
  have hp := (physical v).2.2
  omega

theorem paid_shield (extra : ℕ → Prop) (v : ℕ) (one : helper v%576=82)
    (shield : Row314TwoFamilyIndependentFootprints.Shield (helper v)) :
    Row314CommonRank.Paid (cost extra) (ix (tOf v)) := by
  apply paid
  rw [show stock (helper v)=2^30*helper v from shield_stock one shield]
  have hp := (physical v).2.2
  omega

/-- The largest dyadic progression in this Floor scan comes from the
    second disjunct of the genuine Floor definition, using the owner Foot
    witness itself. -/
theorem floor127 (u : ℕ) :
    Row314StratifiedPrice.Floor LowDonors (helper (5610950+16777216*u)) := by
  let z := 2122848733500+6347497291776*u
  right; left
  refine ⟨z,?_,?_⟩
  · change helper (5610950+16777216*u)=82+288*(127+288*z)
    unfold helper z; omega
  · refine ⟨Row314FootRank.b729_105,.of729_105,Row314FootRank.b729_105[5]'(by decide +kernel),
      List.getElem_mem (by decide +kernel),?_⟩
    change (82+288*(226+512*z))%2415919104=2764570258%2415919104
    unfold z; omega

theorem paid127 (extra : ℕ → Prop) (u : ℕ) :
    Row314CommonRank.Paid (cost extra) (ix (44887601+134217728*u)) := by
  have eq : 44887601+134217728*u=tOf (5610950+16777216*u) := by unfold tOf;omega
  rw [eq]
  apply paid_floor extra _ (by unfold helper;omega) _ (floor127 u)
  unfold Row314OwnThreeFourFive.Raised helper
  omega

#print axioms floor127
#print axioms paid127
#print axioms first
#print axioms second
#print axioms physical
#print axioms buyer_price
#print axioms paid
#print axioms paid_floor
#print axioms paid_shield
end CollatzConjecture.DirectFortyReceipts
