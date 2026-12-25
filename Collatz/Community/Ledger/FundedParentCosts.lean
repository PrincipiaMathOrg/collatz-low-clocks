import Collatz.Community.Ledger.FundedParentGeometry
import Collatz.Community.Ledger.FourthCofinalStrict
namespace CollatzConjecture.FundedParentCosts
open Function Finset EvenCoverActualParent TriplingNineStackedThree
open FourthCofinalGeometry (gate q)
open FundedParentGeometry (outer)
open private prior from Collatz.Community.Ledger.FourthCofinalStrict
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem coordinates (t : ℕ) : ∃ X,4310<X ∧ gate t=1584*X-4310 ∧ outer t=23698162860765431943225*X-101 := by
  let v:=2^FundedParentGeometry.height t
  have pos : 0<v := Nat.two_pow_pos _
  have eq : FourthCofinalGeometry.height t=180+FundedParentGeometry.height t := by
    unfold FourthCofinalGeometry.height FundedParentGeometry.height;omega
  refine ⟨2^300*v,by omega,?_,?_⟩
  · unfold gate FourthCofinalPrefix.D
    rw [eq,pow_add]
    change 1584*2^120*(2^180*v)-4310=1584*(2^300*v)-4310
    have mul (a b c x : ℕ) : a*b*(c*x)=a*(b*c*x) := by ring
    rw [mul,show (2:ℕ)^120*2^180=2^300 by decide +kernel]
  unfold outer FundedParentPrefix.D
  exact congrArg (fun n : ℕ=>n-101) (Nat.mul_assoc _ _ _)

theorem costs (t : ℕ) : Bottom (outer t) ∧ W (outer t)=81000*outer t ∧ gate t<outer t ∧
    1460*W (outer t)<W (gate t) ∧ W (gate t)≤5462*W (outer t) := by
  obtain ⟨z,hz⟩:=FundedParentGeometry.address t
  have ph : outer t%1152=667 := by rw [hz];omega
  have bot : Bottom (outer t) := Or.inr (Or.inl (by omega))
  have feeB : W (outer t)=81000*outer t := MersenneAdjacentPrice.exact_fee (by
    right;refine ⟨by omega,?_,by omega⟩;rintro ⟨k,h⟩;norm_num at h;omega)
  have src : gate t=EightGateMixedRow.source (q t) := (FourthCofinalGeometry.address t).1
  have feeD : W (gate t)=ExactEvenGatePrice.rate*gate t := by rw [src];exact EightGateOuterPurchase.price _
  have floor (X : ℕ) (big : 4310<X) :
      let d:=1584*X-4310
      let b:=23698162860765431943225*X-101
      d<b ∧ 1460*(81000*b)<4847351494247474857508864000*d ∧
      4847351494247474857508864000*d≤5462*(81000*b) := by clear * - big;dsimp;omega
  obtain ⟨X,big,lo,hi⟩:=coordinates t
  refine ⟨bot,feeB,?_⟩
  rw [feeB,feeD,show ExactEvenGatePrice.rate=4847351494247474857508864000 by decide +kernel,lo,hi]
  exact floor X big

theorem physical (t : ℕ) : gate t∈SingleBottomPrice.frontier (outer t) ∧ gate t∉FourthWordPurchase.frontier (outer t) := by
  let b:=outer t
  let g:=gate t
  obtain ⟨bot,_,small,low,high⟩:=costs t
  change g<b at small
  change 1460*W b<W g at low
  change W g≤5462*W b at high
  have src : g=EightGateMixedRow.source (q t) := (FourthCofinalGeometry.address t).1
  have phase : g%3456=298 := by rw [src];unfold EightGateMixedRow.source;omega
  have index : g/3456=q t := by rw [src];unfold EightGateMixedRow.source;omega
  have deep : DeepTypedWords.gain (g/3456)=576 := by
    have r:=(FourthCofinalGeometry.address t).2.1
    rw [index];unfold DeepTypedWords.gain;split <;> omega
  have top:=(ScaledOuterTrajectories.compact bot).2.1
  change b≤ScaledOuterTrajectories.top b at top
  have cash : W b≤W g := by omega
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

#print axioms costs
#print axioms physical
end CollatzConjecture.FundedParentCosts
