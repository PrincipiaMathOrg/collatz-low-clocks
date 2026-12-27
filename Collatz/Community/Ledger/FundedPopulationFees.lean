import Collatz.Community.Ledger.FundedPopulationStrip
import Collatz.Community.Ledger.FundedParentCosts
namespace CollatzConjecture.FundedPopulationFees
open Function Finset EvenCoverActualParent TriplingNineStackedThree
open FundedPopulationStrip (a E b d K)
open FourthCofinalGeometry (gate q)
open private prior from Collatz.Community.Ledger.FourthCofinalStrict
set_option maxHeartbeats 3300000
set_option maxRecDepth 30000

/-- The original non-geometric gate tests are uniform over every actual
bottom caller in the indicated literal fee interval. -/
theorem physical {b t : ℕ} (bot : Bottom b) (small : gate t< b)
    (low : 1460*W b< W (gate t)) (high : W (gate t)≤5462*W b) :
    gate t∈SingleBottomPrice.frontier b ∧ gate t∉FourthWordPurchase.frontier b := by
  let g:=gate t
  change g< b at small
  change 1460*W b< W g at low
  change W g≤5462*W b at high
  have src : g=EightGateMixedRow.source (q t) := (FourthCofinalGeometry.address t).1
  have phase : g%3456=298 := by rw [src];unfold EightGateMixedRow.source;omega
  have index : g/3456=q t := by rw [src];unfold EightGateMixedRow.source;omega
  have deep : DeepTypedWords.gain (g/3456)=576 := by
    have r:=(FourthCofinalGeometry.address t).2.1
    rw [index];unfold DeepTypedWords.gain;split <;> omega
  have top:=(ScaledOuterTrajectories.compact bot).2.1
  change b≤ ScaledOuterTrajectories.top b at top
  have cash : W b≤ W g := by omega
  have initial : g∈ScaledResidualRecursion.frontier b := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr (by omega),by omega,cash,(prior t).1⟩,(prior t).2⟩
  have past : g∈EightGateOuterPurchase.frontier b := mem_filter.mpr ⟨initial,by rintro ⟨_,bad⟩;omega⟩
  have old : g∈DeepTypedPurchase.frontier b := mem_filter.mpr ⟨past,by
    rintro ⟨_,bad⟩;rw [deep] at bad;omega⟩
  have third : g∈ThirdTypedPurchase.frontier b := mem_filter.mpr ⟨old,by
    rintro ⟨_,bad⟩;rw [index,(FourthCofinalStrict.separate t).2.1] at bad;omega⟩
  constructor
  · apply mem_filter.mpr;refine ⟨third,?_⟩
    rintro ⟨_,hit,_⟩;rw [index] at hit;exact (FourthCofinalStrict.separate t).1 hit
  intro retained
  exact (mem_filter.mp retained).2 ⟨phase,by rw [index,(FourthCofinalStrict.separate t).2.2];exact high⟩


/-- Exact original tariffs for the entire top quarter, before the parity cut. -/
theorem fees {m v : ℕ} (row : v%27=1) (lo : 3*2^(E m)≤4*v) (hi : v<2^(E m)) :
    Bottom (b m v) ∧ W (b m v)=81000*b m v ∧ d m< b m v ∧
    1460*W (b m v)< W (d m) ∧ W (d m)≤5462*W (b m v) := by
  obtain ⟨z,addr⟩:=FundedPopulationStrip.address (m:=m) row
  have phase : b m v%1152=667 := by rw [addr];omega
  have bot : Bottom (b m v) := Or.inr (Or.inl (by omega))
  have price : W (b m v)=81000*b m v := MersenneAdjacentPrice.exact_fee (by
    right;refine ⟨by omega,?_,by omega⟩;rintro ⟨k,h⟩;norm_num at h;omega)
  have src : d m=EightGateMixedRow.source (q (28*m)) := (FourthCofinalGeometry.address (28*m)).1
  have tariff : W (d m)=ExactEvenGatePrice.rate*d m := by rw [src];exact EightGateOuterPurchase.price _
  refine ⟨bot,price,?_⟩
  rw [price,tariff,show ExactEvenGatePrice.rate=4847351494247474857508864000 by decide +kernel]
  have exactBand (x y : ℕ) (big : 4310< y) (lower : 3*y≤4*x) (upper : x≤ y) :
      let g:=1584*y-4310
      let w:=23698162860765431943225*x-101
      g< w ∧ 1460*(81000*w)<4847351494247474857508864000*g ∧
      4847351494247474857508864000*g≤5462*(81000*w) := by clear * - big lower upper;dsimp;omega
  let x:=2^(a m)*v
  let y:=2^(a m+E m)
  have big : 4310< y := (by decide : 4310<(2:ℕ)^13).trans_le
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by unfold a;omega : 13≤ a m+E m))
  have bottom : 3*y≤4*x := by
    have f:=Nat.mul_le_mul_left (2^(a m)) lo
    dsimp [x,y];rw [pow_add]
    calc _ = 2^(a m)*(3*2^(E m)) := by ring
         _ ≤ _ := f
         _ = _ := by ring
  have top : x≤ y := by dsimp [x,y];rw [pow_add];exact Nat.mul_le_mul_left _ hi.le
  have form : b m v=23698162860765431943225*x-101 := by unfold b K;dsimp [x];rw [Nat.mul_assoc]
  rw [FundedPopulationStrip.gate,form]
  exact exactBand x y big bottom top

#print axioms physical
#print axioms fees
end CollatzConjecture.FundedPopulationFees
