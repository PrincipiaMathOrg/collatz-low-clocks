import Collatz.Community.Ledger.FourthWordPurchase
import Collatz.Community.Ledger.MersenneAdjacentPrice
namespace CollatzConjecture.FourthPhysicalWitness
open Function Finset EvenCoverActualParent EvenCoverParentDensity TriplingNineStackedThree
set_option maxRecDepth 64000
set_option maxHeartbeats 4000000
def q : ℕ := 2877004962052228683424736818970180440713579578712682485076
def parent : ℕ := 148755779218786884348423690975610581461782122298016469597488166146408602921987291
def gate : ℕ := EightGateMixedRow.source q

private def ok (x y : ℕ) : Bool := decide (2<x ∧ gate+288<196609*x ∧ x≠y)
private def scan : ℕ→ℕ→ℕ→Bool
  | 0,x,y=>ok x y
  | j+1,x,y=>ok x y && scan j (shortcutStep x) (shortcutStep y)
private theorem sound (n x y : ℕ) (h : scan n x y=true) (j : ℕ) (lim : j≤n) :
    ok (shortcutStep^[j] x) (shortcutStep^[j] y)=true := by
  induction n generalizing x y j with
  | zero => have e : j=0 := by omega
            subst j;exact h
  | succ n ih =>
    obtain ⟨now,tail⟩:=Bool.and_eq_true_iff.mp h
    cases j with
    | zero=>exact now
    | succ j=>simpa only [iterate_succ_apply] using ih _ _ tail j (by omega)

theorem inside (j : ℕ) (lim : j ≤ max 768 gate.log2) :
    2<shortcutStep^[j] gate ∧ gate+288<196609*shortcutStep^[j] gate ∧
      shortcutStep^[j] gate≠shortcutStep^[j] (9*gate-1) := by
  have period : max 768 gate.log2=768 := by decide +kernel
  have eval : scan 768 gate (9*gate-1)=true := by decide +kernel
  exact of_decide_eq_true (sound 768 _ _ eval j (period ▸ lim))

private theorem prior : Accepted gate≠true ∧ ScaledResidualRecursion.smaller gate=false := by
  constructor
  · intro yes
    rcases Bool.or_eq_true_iff.mp yes with ready|meet
    · obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp ready
      have lim:=List.mem_range.mp mem
      change j < max 768 gate.log2+1 at lim
      have wall:=(inside j (by omega)).2.1
      obtain ⟨_,_,cash,_⟩:=of_decide_eq_true ok
      have coef:=Nat.mul_le_mul_right (shortcutStep^[j] gate) (by decide +kernel : 196609≤ CommonRankParentTail.budget)
      omega
    obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp meet
    have lim:=List.mem_range.mp mem
    change j < max 768 gate.log2+1 at lim
    obtain ⟨big,_,off⟩:=inside j (by omega)
    rcases of_decide_eq_true ok with eq|⟨l,_⟩|⟨l,_⟩
    · exact off eq
    · omega
    · omega
  apply Bool.eq_false_iff.mpr
  intro paid
  obtain ⟨j,mem,ok⟩:=List.any_eq_true.mp (Bool.and_eq_true_iff.mp paid).1
  have lim:=List.mem_range.mp mem
  change j < max 768 gate.log2+1 at lim
  have h:=(inside j (by omega)).2.1
  obtain ⟨_,cost⟩:=of_decide_eq_true ok
  unfold ExactEvenGatePrice.last at cost;omega


theorem separate : ¬OneBottomTransport.hit q ∧ ThirdTypedWords.gain q=1460 ∧ FourthWordBook.gain q=5462 := by
  decide +kernel

theorem physical : gate∈SingleBottomPrice.frontier parent ∧ gate∉FourthWordPurchase.frontier parent := by
  have bot : Bottom parent := Or.inr (Or.inl (by decide +kernel))
  have feeB : W parent=81000*parent := MersenneAdjacentPrice.exact_fee (by
    right;exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩)
  have feeD : W gate=ExactEvenGatePrice.rate*gate := EightGateOuterPurchase.price q
  have low : 1460*W parent<W gate := by rw [feeB,feeD];decide +kernel
  have high : W gate≤5462*W parent := by rw [feeB,feeD];decide +kernel
  have small : gate<parent := by decide +kernel
  have phase : gate%3456=298 := by decide +kernel
  have index : gate/3456=q := by decide +kernel
  have deep : DeepTypedWords.gain (gate/3456)=576 := by decide +kernel
  have top:=(ScaledOuterTrajectories.compact bot).2.1
  have cash : W parent≤W gate := by omega
  have initial : gate∈ScaledResidualRecursion.frontier parent := mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_range.mpr (by omega),by decide +kernel,cash,prior.1⟩,prior.2⟩
  have past : gate∈EightGateOuterPurchase.frontier parent := mem_filter.mpr ⟨initial,by rintro ⟨_,bad⟩;omega⟩
  have old : gate∈DeepTypedPurchase.frontier parent := mem_filter.mpr ⟨past,by
    rintro ⟨_,bad⟩;rw [deep] at bad;omega⟩
  have third : gate∈ThirdTypedPurchase.frontier parent := mem_filter.mpr ⟨old,by
    rintro ⟨_,bad⟩;rw [index,separate.2.1] at bad;omega⟩
  constructor
  · apply mem_filter.mpr;refine ⟨third,?_⟩
    rintro ⟨_,hit,_⟩;rw [index] at hit;exact separate.1 hit
  intro retained
  exact (mem_filter.mp retained).2 ⟨phase,by rw [index,separate.2.2];exact high⟩

#print axioms inside
#print axioms physical
end CollatzConjecture.FourthPhysicalWitness
