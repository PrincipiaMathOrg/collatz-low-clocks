import Collatz.Community.Ledger.NativeProfileFlow
import Collatz.Community.Ledger.NativeLowerDepthSource
import Collatz.Community.Ledger.HOneBoundaryPayment
import Collatz.Community.Ledger.LowerDepthBuyer0
import Collatz.Community.Ledger.LowerDepthBuyer1
import Collatz.Community.Ledger.LowerDepthBuyer2
import Collatz.Community.Ledger.LowerDepthBuyer3
import Collatz.Community.Ledger.LowerDepthBuyer4
import Collatz.Community.Ledger.LowerDepthBuyer5
import Collatz.Community.Ledger.LowerDepthBuyer7
import Collatz.Community.Ledger.RayFortyClass1841
namespace CollatzConjecture.NativeLowerDepthPayment
open Row314CommonRank (parent Below)
open ThreeLowPairRank (Q)
open NativeProfileFlow (Eligible Supported)
open HeavyLockOriginalPrice (cost Mark)
open NativeLowerDepthProfileData (Covered)
open Row314TwoFamilyIndependentFootprints (Shield)
open private Callback from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxHeartbeats 5000000
theorem smaller {h c : ℕ} (cb : Callback h) (inBook : Covered (parent h)) (shield : Shield (parent h)) (ok : Eligible (parent h) c) (extra : ℕ→Prop) :
    0<c ∧ c%9=1 ∧ cost extra c<cost extra (parent h) :=by
  classical
  obtain ⟨fl,five,nr,lt⟩:=ok
  refine ⟨by omega,by omega,?_⟩
  have k : 0<Row314CostedPointed.K := Nat.succ_pos _
  rw [NativeLowerDepthSource.priced cb inBook shield]
  by_cases marked : Mark extra c
  · rw [show cost extra c=c from Row314CostlyTerminalLift.at_discount marked]
    exact lt.trans_le (Nat.le_mul_of_pos_left _ k)
  rw [show cost extra c=Row314CostedPointed.K*RayFortyClass1841.stock c from Row314CostlyTerminalLift.at_retained marked]
  rw [RayFortyClass1841.floor_stock five nr fl]
  exact Nat.mul_lt_mul_of_pos_left lt k
theorem original {h : ℕ} (cb : Callback h) (inBook : Covered (parent h)) (shield : Shield (parent h)) (route : Supported (parent h))
    (extra : ℕ→Prop) {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (below : Below (cost extra) P (parent h)) :
    Q P (parent h) :=by
  apply route P inv
  intro c ok
  obtain ⟨pos,one,cheap⟩:=smaller cb inBook shield ok extra
  exact below c pos one cheap
theorem support {h : ℕ} (cb : Callback h) (inBook : Covered (parent h)) (shield : Shield (parent h)) (route : Supported (parent h)) :
    ∀ P : ℕ→Prop, (∀ n,P n↔P (shortcutStep n)) → Below Row314CrossedFloorBatchCriterion.weight P (parent h) → Q P (parent h) :=
  fun _ inv=>original cb inBook shield route Extra inv
theorem pay {h : ℕ} (cb : Callback h) (inBook : Covered (parent h)) (shield : Shield (parent h)) :
    ∀ P : ℕ→Prop, (∀ n,P n↔P (shortcutStep n)) → Below Row314CrossedFloorBatchCriterion.weight P (parent h) → Q P (parent h) :=by
  obtain ⟨f,mem,z,eq⟩:=inBook
  simp only [NativeLowerDepthProfileData.buyers,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply support cb ⟨_,by decide +kernel,z,eq⟩ shield
    exact eq.symm ▸ LowerDepthBuyer0.paid z
  · exact eq.symm ▸ HOneBoundaryPayment.support z
  · apply support cb ⟨_,by decide +kernel,z,eq⟩ shield
    exact eq.symm ▸ LowerDepthBuyer2.paid z
  · apply support cb ⟨_,by decide +kernel,z,eq⟩ shield
    exact eq.symm ▸ LowerDepthBuyer5.paid z
  · apply support cb ⟨_,by decide +kernel,z,eq⟩ shield
    exact eq.symm ▸ LowerDepthBuyer7.paid z
  · apply support cb ⟨_,by decide +kernel,z,eq⟩ shield
    exact eq.symm ▸ LowerDepthBuyer3.paid z
  · apply support cb ⟨_,by decide +kernel,z,eq⟩ shield
    exact eq.symm ▸ LowerDepthBuyer1.paid z
  · apply support cb ⟨_,by decide +kernel,z,eq⟩ shield
    exact eq.symm ▸ LowerDepthBuyer4.paid z
#print axioms pay
#print axioms smaller
#print axioms support
end CollatzConjecture.NativeLowerDepthPayment
