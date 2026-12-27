import Collatz.Community.Ledger.FourthCofinalStrict
import Collatz.Community.Ledger.FifthRowPurchase
namespace CollatzConjecture.FifthOriginalStrict
open Function Finset EvenCoverActualParent EvenCoverParentDensity TriplingNineStackedThree
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
open FourthCofinalGeometry (gate q address height)
open private prior from Collatz.Community.Ledger.FourthCofinalStrict
open FourthCofinalStrict (separate)

def parent (t : ℕ) := 10498920282104124672*gate t+91

theorem prior_cap (i : ℕ) : let n:=1342+15552*i
    let scale:=DeepTypedWords.units (n%576)
    let m:=FourthWordBook.gain i
    m*scale*n<DeepTypedWords.fifth*EightGateMixedRow.source i ∧
      DeepTypedWords.fifth*EightGateMixedRow.source i ≤ (m+1)*scale*n := by
  dsimp only
  have row : ((1342+15552*i)%576)%144=46 := by omega
  unfold DeepTypedWords.units DeepTypedWords.fifth EightGateMixedRow.source FourthWordBook.gain
  rw [ite_eq_left row]
  split <;> omega

theorem refines (B : ℕ) : FifthRowPurchase.frontier B ⊆ FourthWordPurchase.frontier B := by
  intro e kept
  obtain ⟨old,avoid⟩:=mem_filter.mp kept
  apply mem_filter.mpr
  refine ⟨old,?_⟩
  rintro ⟨row,budget⟩
  have narrow : FourthWordBook.gain (e/3456) ≤ FifthRowBook.gain (e/3456) := by
    have inc:=(FifthRowBook.range (e/3456)).1
    unfold FourthWordBook.gain
    split <;> omega
  exact avoid ⟨row,budget.trans (Nat.mul_le_mul_right _ narrow)⟩

theorem physical (t : ℕ) : gate t∈FourthWordPurchase.frontier (parent t) ∧
    gate t∉FifthRowPurchase.frontier (parent t) := by
  let g:=gate t
  let b:=parent t
  have form : b=10498920282104124672*g+91 := rfl
  have ph : b%1152=91 := by rw [form];omega
  have bot : Bottom b := Or.inr (Or.inl (by omega))
  have feeB : W b=81000*b := MersenneAdjacentPrice.exact_fee (by
    right;refine ⟨by omega,?_,by omega⟩;rintro ⟨j,h⟩;norm_num at h;omega)
  have src : g=EightGateMixedRow.source (q t) := (address t).1
  have feeD : W g=ExactEvenGatePrice.rate*g := by rw [src];exact EightGateOuterPurchase.price _
  have r : ExactEvenGatePrice.rate=4847351494247474857508864000 := by decide +kernel
  have phase : g%3456=298 := by rw [src];unfold EightGateMixedRow.source;omega
  have index : g/3456=q t := by rw [src];unfold EightGateMixedRow.source;omega
  have low : 5462*W b<W g := by rw [feeB,feeD,r,form];omega
  have high : W g≤5843*W b := by rw [feeB,feeD,r,form];omega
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
  have base : g∈SingleBottomPrice.frontier b := by
    apply mem_filter.mpr;refine ⟨third,?_⟩
    rintro ⟨_,hit,_⟩;rw [index] at hit;exact (separate t).1 hit
  refine ⟨mem_filter.mpr ⟨base,?_⟩,?_⟩
  · rintro ⟨_,old⟩
    rw [index,(separate t).2.2] at old
    exact (Nat.not_le_of_gt low) old
  · intro retained
    apply (mem_filter.mp retained).2
    refine ⟨phase,?_⟩;rw [index]
    exact high.trans (Nat.mul_le_mul_right _ (FifthRowBook.range (q t)).1)

theorem cofinal (N : ℕ) : ∃ t,N<gate t ∧ N<parent t ∧
    gate t∈FourthWordPurchase.frontier (parent t) ∧ gate t∉FifthRowPurchase.frontier (parent t) := by
  have large:=Nat.lt_two_pow_self (n:=N)
  have up : 2^N ≤ 2^height N := Nat.pow_le_pow_right (by decide) (by unfold height;omega)
  have g : N<gate N := by unfold gate FourthCofinalPrefix.D;omega
  refine ⟨N,g,?_,physical N⟩
  unfold parent;omega

#print axioms prior_cap
#print axioms refines
#print axioms cofinal
end CollatzConjecture.FifthOriginalStrict
