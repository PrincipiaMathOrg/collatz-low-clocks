import Collatz.Community.Ledger.NativeProfileFlow
import Collatz.Community.Ledger.NativeUpperProfileSource
import Collatz.Community.Ledger.RayFortyClass1841
namespace CollatzConjecture.NativeUpperProfileSpend
open Row314CommonRank (parent Below)
open ThreeLowPairRank (Q)
open NativeProfileFlow (Eligible Supported)
open HeavyLockOriginalPrice (cost Mark)
open NativeUpperProfileSieve (E)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxHeartbeats 5000000
theorem smaller {h c : ℕ} (cb : Callback h) (deep : 65536∣E (parent h)) (ok : Eligible (parent h) c) (extra : ℕ→Prop) :
    0<c ∧ c%9=1 ∧ cost extra c<cost extra (parent h) :=by
  classical
  obtain ⟨fl,five,nr,lt⟩:=ok
  refine ⟨by omega,by omega,?_⟩
  have k : 0<Row314CostedPointed.K := Nat.succ_pos _
  rw [NativeUpperProfileSource.priced cb deep]
  by_cases marked : Mark extra c
  · rw [show cost extra c=c from Row314CostlyTerminalLift.at_discount marked]
    exact lt.trans_le (Nat.le_mul_of_pos_left _ k)
  rw [show cost extra c=Row314CostedPointed.K*RayFortyClass1841.stock c from Row314CostlyTerminalLift.at_retained marked]
  rw [RayFortyClass1841.floor_stock five nr fl]
  exact Nat.mul_lt_mul_of_pos_left lt k
theorem original {h : ℕ} (cb : Callback h) (deep : 65536∣E (parent h)) (route : Supported (parent h))
    (extra : ℕ→Prop) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (below : Below (cost extra) P (parent h)) :
    Q P (parent h) :=by
  apply route P inv
  intro c ok
  obtain ⟨pos,one,cheap⟩:=smaller cb deep ok extra
  exact below c pos one cheap
theorem support {h : ℕ} (cb : Callback h) (deep : 65536∣E (parent h)) (route : Supported (parent h)) :
    ∀ P : ℕ→Prop, (∀ n,P n↔P (shortcutStep n)) → Below Row314CrossedFloorBatchCriterion.weight P (parent h) → Q P (parent h) :=
  fun _ inv=>original cb deep route Extra inv
#print axioms smaller
#print axioms support
end CollatzConjecture.NativeUpperProfileSpend
