import Collatz.Community.Ledger.OriginalUpperCycleChain
import Collatz.Community.Ledger.HeavyLockOriginalPrice
import Collatz.Community.Ledger.RayFortyClass1841
namespace CollatzConjecture.OriginalUpperCyclePayment
open OriginalUpperCycleChain (b q param lock Fit)
open HeavyLockOriginalPrice (cost Mark)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 60000
set_option maxHeartbeats 16000000

theorem ticket {t c : ℕ} (deep : lock t) (fit : Fit (b t) c) (extra : ℕ→Prop) :
    0<c ∧ c%9=1 ∧ cost extra c<cost extra (b t) :=by
  classical
  obtain ⟨fl,five,nr,lt⟩:=fit
  have short : 4096∣940+6561*HeavyLockShieldWitness.q t :=by
    exact dvd_trans (by decide +kernel : 4096∣2^36) deep
  have price : cost extra (b t)=Row314CostedPointed.K*(2^30*b t) :=HeavyLockOriginalPrice.price extra short
  refine ⟨by omega,by omega,?_⟩
  have k : 0<Row314CostedPointed.K := Nat.succ_pos _
  rw [price]
  by_cases marked : Mark extra c
  · rw [show cost extra c=c from Row314CostlyTerminalLift.at_discount marked]
    exact lt.trans_le (Nat.le_mul_of_pos_left _ k)
  rw [show cost extra c=Row314CostedPointed.K*RayFortyClass1841.stock c from Row314CostlyTerminalLift.at_retained marked]
  rw [RayFortyClass1841.floor_stock five nr fl]
  exact Nat.mul_lt_mul_of_pos_left lt k

theorem pay {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (extra : ℕ→Prop)
    {t : ℕ} (deep : lock t) (below : Below (cost extra) P (b t)) : Q P (b t) :=by
  obtain ⟨u,rfl⟩:=OriginalUpperCycleChain.locate deep
  apply OriginalUpperCycleChain.path inv u
  intro c fl
  obtain ⟨pos,unit,fee⟩:=ticket deep fl extra
  exact below c pos unit fee
theorem support {t : ℕ} (deep : lock t) : ∀ P : ℕ→Prop, (∀ n,P n↔P (shortcutStep n)) →
    Below Row314CrossedFloorBatchCriterion.weight P (b t) → Q P (b t) :=
  fun _ inv=>pay inv Extra deep
#print axioms support
#print axioms pay
#print axioms ticket
end CollatzConjecture.OriginalUpperCyclePayment
