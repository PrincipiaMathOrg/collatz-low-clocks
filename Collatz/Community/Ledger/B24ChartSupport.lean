import Collatz.Community.Ledger.B24ChartForestAll
import Collatz.Community.Ledger.B24ChartStockBook0
import Collatz.Community.Ledger.B24ChartStockBook1
import Collatz.Community.Ledger.B24ChartStockBook2
import Collatz.Community.Ledger.B24ChartStockBook3
import Collatz.Community.Ledger.ExactDepth24Ray
import Collatz.Community.Ledger.RayEighthClass3889
import Collatz.Community.Ledger.RayFortyOriginalBridge

/-! # Below-to-Q on the exact-depth-24 original H1 ray (part lean-d73e7701f3a1)

`B24 v = 115384843080080722 + 2495937495082991616*v = HeavyLockShieldWitness.buyer (3028+65536*v)`.
The 922-leaf / 581-helper certificate of n-a2b41a16b0 (raw sha256
a40a336c2d24cb4b9c44a088b83480ac5a98159dba2fba32f9d0254fa8190e59) is replayed in
`B24ChartForest*` (`NativeUpperPathAPI.verify`, kernel computation, over a complete dyadic
partition of `v`), and every helper has an actual catalogue receipt in `B24ChartStockBook*`
(Interior PathData, Called Paired + companion Foot, or Direct gate). Helpers then cost at most
`K` times their value (`RayFortyClass1841.floor_stock`), strictly below the buyer's full retained
wallet `K*(2^30*B24 v)` (`HeavyLockOriginalPrice.price` at exact depth 24, `ExactDepth24Ray`).
This gives `Supports old (B24 v) (old (B24 v))`, and `RayFortyOriginalBridge.pay_if_supported`
(through `Row314OriginalWallet.pay_if_original`) transfers it to the current rank:
`below_to_Q`. -/

namespace CollatzConjecture.B24ChartSupport
open B24ChartForms (forms pool buyer)
open NativeUpperPathAPI (Form value upper Wallet)
open B24ChartStock (Ready)
open RayOddChartRealization (Fit)
open RayEighthClass3889 (cost Mark)
open Row314CertifiedBudgetRank (Supports)
open Row314PrepaidFrontier (old)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 65000
set_option maxHeartbeats 20000000

theorem eligible {f : Form} (m : f∈forms) : Ready f.a f.s := by
  simp only [forms,List.mem_append,or_assoc] at m
  rcases m with m|m|m|m|m|m|m|m|m|m|m|m
  · exact B24ChartStockBook.stock0 m
  · exact B24ChartStockBook.stock1 m
  · exact B24ChartStockBook.stock2 m
  · exact B24ChartStockBook.stock3 m
  · exact B24ChartStockBook.stock4 m
  · exact B24ChartStockBook.stock5 m
  · exact B24ChartStockBook.stock6 m
  · exact B24ChartStockBook.stock7 m
  · exact B24ChartStockBook.stock8 m
  · exact B24ChartStockBook.stock9 m
  · exact B24ChartStockBook.stock10 m
  · exact B24ChartStockBook.stock11 m

theorem all_z {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (z : ℕ)
    (fund : ∀ c,Fit (value buyer z) c→NativeUpperPathAPI.Q P c) :
    NativeUpperPathAPI.Q P (value buyer z) :=by
  have wallet : ∀ x,x=z→Wallet pool P x :=by
    intro x eq
    subst x
    intro i
    have small : i.val<forms.length :=by simpa [pool] using i.isLt
    have member : forms[i.val]∈forms := List.getElem_mem small
    have ready:=eligible member
    have ap : 0<forms[i.val].a :=by
      have one := (ready 0).2.1
      simp only [Nat.mul_zero,Nat.add_zero] at one
      omega
    have paid : NativeUpperPathAPI.Q P (value forms[i.val] z) :=fund _ (ready z)
    change 0<pool[i.val].a ∧ NativeUpperPathAPI.Q P (value pool[i.val] z)
    simpa only [pool,List.getElem_toArray] using And.intro ap paid
  have answer:=B24ChartForest.all inv wallet z
  rw [Nat.one_mul,Nat.zero_add] at answer
  have pos : 0<buyer.a :=by decide +kernel
  simpa only [NativeUpperPathAPI.Q,NativeUpperPathAPI.upper_value pos] using answer rfl

/-- The exact-depth-24 ray. -/
def B24 (v : ℕ) : ℕ := 115384843080080722 + 2495937495082991616*v

theorem b_eq (z : ℕ) : value buyer z = B24 z := rfl

/-- Full retained original wallet at every point of the ray, for every `extra`. -/
theorem buyer_price (extra : ℕ → Prop) (z : ℕ) :
    cost extra (B24 z)=Row314CostedPointed.K*(2^30*B24 z) := by
  have h := HeavyLockOriginalPrice.price extra (ExactDepth24Ray.hit z)
  rw [ExactDepth24Ray.form z] at h
  exact h

theorem priced {z c : ℕ} (fit : Fit (B24 z) c) (extra : ℕ→Prop) :
    0<c ∧ c%9=1 ∧ cost extra c<cost extra (B24 z) :=by
  classical
  obtain ⟨fl,five,nr,lt⟩:=fit
  refine ⟨by omega,by omega,?_⟩
  have k : 0<Row314CostedPointed.K := Nat.succ_pos _
  rw [buyer_price]
  by_cases marked : Mark extra c
  · rw [show cost extra c=c from Row314CostlyTerminalLift.at_discount marked]
    exact lt.trans_le (Nat.le_mul_of_pos_left _ k)
  rw [show cost extra c=Row314CostedPointed.K*RayFortyClass1841.stock c from
      Row314CostlyTerminalLift.at_retained marked,
    RayFortyClass1841.floor_stock five nr fl]
  exact Nat.mul_lt_mul_of_pos_left lt k

theorem original {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (extra : ℕ→Prop)
    (z : ℕ) (below : Row314CommonRank.Below (cost extra) P (B24 z)) :
    ThreeLowPairRank.Q P (B24 z) :=by
  apply all_z inv
  intro c ok
  obtain ⟨pos,unit,cheap⟩:=priced ok extra
  exact below c pos unit cheap

/-- Original-budget support on the whole exact-depth-24 ray. -/
theorem supports_old (v : ℕ) : Supports old (B24 v) (old (B24 v)) :=
  fun _ inv below => original inv Extra v below

/-- **Below-to-Q** at the current rank on the exact-depth-24 ray, for every `v`. -/
theorem below_to_Q (P : ℕ → Prop) (v : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below Row314ResidualBuyerRank.rank P (B24 v)) :
    ThreeLowPairRank.Q P (B24 v) :=
  RayFortyOriginalBridge.pay_if_supported inv (supports_old v) below

#print axioms supports_old
#print axioms below_to_Q
end CollatzConjecture.B24ChartSupport
