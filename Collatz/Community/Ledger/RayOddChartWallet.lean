import Collatz.Community.Ledger.RayOddChartFull
import Collatz.Community.Ledger.RayEighthClass3889
namespace CollatzConjecture.RayOddChartWallet
open RayOddChartForms (buyer)
open NativeUpperPathAPI (value)
open RayOddChartRealization (Fit)
open RayEighthClass3889 (cost Mark)
open Row314TwoFamilyIndependentFootprints (Shield)
open RayFortyClass1841 (stock)
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxHeartbeats 10000000
set_option maxRecDepth 60000

abbrev b (z : ℕ) := value buyer z

set_option maxHeartbeats 1500000

private theorem recover (v i j : ℕ) (eq : v+4096*i=1465+4096*j) :
    ∃ z, v=1465+4096*z := ⟨j-i,by omega⟩

private theorem physical_eq (z : ℕ) :
    48158230212370+169075682574336*(1465+4096*z)=b z := by
  change 48158230212370+169075682574336*(1465+4096*z)=247744033201614610+692533995824480256*z
  ring

private theorem inv_eq (v : ℕ) :
    v+4096*(4715318323304*v+1343075383840) =
    1465+22795*(27*(8938342108+31381059609*v)+2049) := by ring

private theorem aligned {v : ℕ} (h : 4096 ∣ 27*(8938342108+31381059609*v)+2049) :
    ∃ z : ℕ, v=1465+4096*z ∧ 48158230212370+169075682574336*v=b z := by
  obtain ⟨q,hq⟩:=h
  have e : v+4096*(4715318323304*v+1343075383840)=1465+4096*(22795*q) := by
    calc
      _ = 1465+22795*(27*(8938342108+31381059609*v)+2049) := inv_eq v
      _ = _ := by rw [hq];ring
  obtain ⟨z,hz⟩:=recover v _ _ e
  exact ⟨z,hz,(congrArg (fun a => 48158230212370+169075682574336*a) hz).trans (physical_eq z)⟩

private theorem double {t : ℕ} (odd : t%2=1) : ∃ j, t+1=2*j :=
  ⟨(t+1)/2,by omega⟩

private theorem twice {x t : ℕ} (eq : x+1=2048*t) (odd : t%2=1) : 4096 ∣ x+2049 := by
  obtain ⟨j,hj⟩:=double odd
  refine ⟨j,?_⟩
  calc
    _ = (x+1)+2048 := by ring
    _ = 2048*(t+1) := by rw [eq];ring
    _ = _ := by rw [hj];ring

theorem chart {v t : ℕ} (eq : 27*(8938342108+31381059609*v)+1=2048*t)
    (odd : t%2=1) :
    ∃ z : ℕ, v=1465+4096*z ∧ 48158230212370+169075682574336*v=b z :=
  aligned (twice eq odd)

set_option maxHeartbeats 10000000
theorem buyer_price (extra : ℕ → Prop) (z : ℕ) :
    cost extra (b z)=Row314CostedPointed.K*(2^30*b z) := by
  classical
  have clear : ¬Mark extra (b z) := by
    rintro ⟨_,_,_,_,_,⟨_,_,used,_⟩,_⟩
    exact RayFortyOneChart.terminals RayFortyOneChart.safe used
      (m:=18345885696) (r:=280260370) (by decide +kernel) (by change (247744033201614610+692533995824480256*z)%18345885696=280260370;omega)
  have sh : Shield (b z) := by
    rw [show b z=27023769890578+21134460321792*(11721+32768*z) by change 247744033201614610+692533995824480256*z=_;ring]
    exact Row314CarrySixShield.direct (Row314RepriceLower.DirectImages.ray40 _)
  have sc : stock (b z)=2^30*b z := shield_stock (by change (247744033201614610+692533995824480256*z)%576=82;omega) sh
  exact (Row314CostlyTerminalLift.at_retained clear).trans
    (congrArg (fun x => Row314CostedPointed.K*x) sc)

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
  apply RayOddChartRealization.all_z inv
  intro c ok
  obtain ⟨pos,unit,cheap⟩:=priced ok extra
  exact below c pos unit cheap

theorem support (z : ℕ) : ∀ P : ℕ→Prop, (∀ n,P n↔P (shortcutStep n)) →
    Below Row314CrossedFloorBatchCriterion.weight P (b z) → Q P (b z) :=
  fun _ inv=>original inv Extra z
private theorem transport (F : ℕ → Prop) (paid : ∀ z, F (b z)) {n : ℕ}
    (hit : ∃ z, n=b z) : F n := by
  obtain ⟨z,rfl⟩:=hit
  exact paid z

theorem all_odd {v t : ℕ} (eq : 27*(8938342108+31381059609*v)+1=2048*t)
    (odd : t%2=1) (P : ℕ → Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    let n := 48158230212370+169075682574336*v
    Below Row314CrossedFloorBatchCriterion.weight P n → Q P n := by
  obtain ⟨z,_,hz⟩:=chart eq odd
  exact transport (fun n => Below Row314CrossedFloorBatchCriterion.weight P n → Q P n)
    (fun i => support i P inv) ⟨z,hz⟩

#print axioms chart
#print axioms all_odd
#print axioms original
#print axioms buyer_price
#print axioms support
end CollatzConjecture.RayOddChartWallet
