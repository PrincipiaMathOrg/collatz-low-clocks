import Collatz.Community.Ledger.FourthWordPurchase
import Collatz.Community.Ledger.MersenneAdjacentPrice
import Collatz.Community.Ledger.FourthCofinalGeometry
namespace CollatzConjecture.FourthCofinalStrict
open Function Finset EvenCoverActualParent EvenCoverParentDensity TriplingNineStackedThree
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
open FourthCofinalGeometry (gate q parent address inside)
private theorem prior (t : ℕ) : Accepted (gate t)≠true ∧ ScaledResidualRecursion.smaller (gate t)=false := by
  constructor
  · intro yes
    rcases Bool.or_eq_true_iff.mp yes with ready|meet
    · obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp ready
      have lim:=List.mem_range.mp mem
      change j < max 768 (gate t).log2+1 at lim
      have wall:=(inside t j (by omega)).2.1
      obtain ⟨_,_,cash,_⟩:=of_decide_eq_true ok
      have coef:=Nat.mul_le_mul_right (shortcutStep^[j] (gate t)) (by decide +kernel : 196609≤ CommonRankParentTail.budget)
      omega
    obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp meet
    have lim:=List.mem_range.mp mem
    change j < max 768 (gate t).log2+1 at lim
    obtain ⟨big,_,off⟩:=inside t j (by omega)
    rcases of_decide_eq_true ok with eq|⟨l,_⟩|⟨l,_⟩
    · exact off eq
    · omega
    · omega
  apply Bool.eq_false_iff.mpr
  intro paid
  obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp (Bool.and_eq_true_iff.mp paid).1
  have lim:=List.mem_range.mp mem
  change j < max 768 (gate t).log2+1 at lim
  have h:=(inside t j (by omega)).2.1
  obtain ⟨_,cost⟩:=of_decide_eq_true ok
  unfold ExactEvenGatePrice.last at cost;omega



theorem separate (t : ℕ) : ¬OneBottomTransport.hit (q t) ∧ ThirdTypedWords.gain (q t)=1460 ∧ FourthWordBook.gain (q t)=5462 := by
  obtain ⟨_,r,s⟩:=address t
  have q0 : q t%16384=5460 := by omega
  refine ⟨?_,?_,?_⟩
  · unfold OneBottomTransport.hit;rw [s,q0];decide +kernel
  · unfold ThirdTypedWords.gain;split <;> omega
  unfold FourthWordBook.gain;split <;> omega

theorem physical (t : ℕ) : gate t∈SingleBottomPrice.frontier (parent t) ∧
    gate t∉FourthWordPurchase.frontier (parent t) := by
  let g:=gate t
  let b:=parent t
  have form : b=14960961401998378752*g+91 := rfl
  have ph : b%1152=91 := by rw [form];omega
  have bot : Bottom b := Or.inr (Or.inl (by omega))
  have feeB : W b=81000*b := MersenneAdjacentPrice.exact_fee (by
    right;refine ⟨by omega,?_,by omega⟩;rintro ⟨j,h⟩;norm_num at h;omega)
  have src : g=EightGateMixedRow.source (q t) := (address t).1
  have feeD : W g=ExactEvenGatePrice.rate*g := by rw [src];exact EightGateOuterPurchase.price _
  have r : ExactEvenGatePrice.rate=4847351494247474857508864000 := by decide +kernel
  have phase : g%3456=298 := by rw [src];unfold EightGateMixedRow.source;omega
  have index : g/3456=q t := by rw [src];unfold EightGateMixedRow.source;omega
  have low : 1460*W b<W g := by rw [feeB,feeD,r,form];omega
  have high : W g≤5462*W b := by rw [feeB,feeD,r,form];omega
  have small : g<b := by rw [form];omega
  have deep : DeepTypedWords.gain (g/3456)=576 := by
    have r:=(address t).2.1
    rw [index];unfold DeepTypedWords.gain;split <;> omega
  have top:=(ScaledOuterTrajectories.compact bot).2.1
  have cash : W b≤W g := by omega
  have initial : g∈ScaledResidualRecursion.frontier b := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr (by omega),by omega,cash,(prior t).1⟩,(prior t).2⟩
  have past : g∈EightGateOuterPurchase.frontier b := mem_filter.mpr ⟨initial,by rintro ⟨_,bad⟩;omega⟩
  have old : g∈DeepTypedPurchase.frontier b := mem_filter.mpr ⟨past,by
    rintro ⟨_,bad⟩;rw [deep] at bad;omega⟩
  have third : g∈ThirdTypedPurchase.frontier b := mem_filter.mpr ⟨old,by
    rintro ⟨_,bad⟩;rw [index,(separate t).2.1] at bad;omega⟩
  constructor
  · apply mem_filter.mpr;refine ⟨third,?_⟩
    rintro ⟨_,hit,_⟩;rw [index] at hit;exact (separate t).1 hit
  intro retained
  exact (mem_filter.mp retained).2 ⟨phase,by rw [index,(separate t).2.2];exact high⟩
#print axioms separate
#print axioms physical
end CollatzConjecture.FourthCofinalStrict
