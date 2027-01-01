import Collatz.Community.Ledger.NativeSecondRealization
import Collatz.Community.Ledger.NativeSecondPrice
import Collatz.Community.Ledger.RayFortyClass1841
namespace CollatzConjecture.NativeSecondWallet
open NativeSecondForms (buyer)
open NativeUpperPathAPI (value)
open NativeSecondRealization (Fit)
open HeavyLockOriginalPrice (cost Mark)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxHeartbeats 10000000
set_option maxRecDepth 60000

abbrev b (z : ℕ) := value buyer z

theorem on_ray (z : ℕ) : b z=NativeSecondShield.buyer z :=by
  rw [NativeSecondShield.physical]
  rfl

theorem buyer_price (extra : ℕ→Prop) (z : ℕ) : cost extra (b z)=Row314CostedPointed.K*(2^30*b z) :=by
  rw [on_ray]
  exact NativeSecondPrice.price extra z

theorem priced {z c : ℕ} (fit : Fit (b z) c) (extra : ℕ→Prop) :
    0<c ∧ c%9=1 ∧ cost extra c<cost extra (b z) :=by
  classical
  obtain ⟨fl,five,nr,lt⟩:=fit
  refine ⟨by omega,by omega,?_⟩
  have k : 0<Row314CostedPointed.K := Nat.succ_pos _
  rw [buyer_price]
  by_cases marked : Mark extra c
  · rw [show cost extra c=c from Row314CostlyTerminalLift.at_discount marked]
    exact lt.trans_le (Nat.le_mul_of_pos_left _ k)
  rw [show cost extra c=Row314CostedPointed.K*RayFortyClass1841.stock c from Row314CostlyTerminalLift.at_retained marked,
    RayFortyClass1841.floor_stock five nr fl]
  exact Nat.mul_lt_mul_of_pos_left lt k

theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (extra : ℕ→Prop)
    (z : ℕ) (below : Below (cost extra) P (b z)) : Q P (b z) :=by
  apply NativeSecondRealization.all_z inv
  intro c ok
  obtain ⟨pos,unit,cheap⟩:=priced ok extra
  exact below c pos unit cheap

theorem support (z : ℕ) : ∀ P : ℕ→Prop, (∀ n,P n↔P (shortcutStep n)) →
    Below Row314CrossedFloorBatchCriterion.weight P (b z) → Q P (b z) :=
  fun _ inv=>original inv Extra z
#print axioms on_ray
#print axioms original
#print axioms buyer_price
#print axioms support
end CollatzConjecture.NativeSecondWallet
