import Collatz.Community.Ledger.ParentBudgetCoverage
import Collatz.Community.Ledger.IndependentRootGuard
import Collatz.Community.Ledger.IndependentParentStrict
import Collatz.Community.Ledger.SingleBottomPrice

namespace CollatzConjecture.IndependentTypedFrontier
open Finset EvenCoverActualParent TriplingNineStackedThree
open IndependentParentFrontier (Menu Q Refines)
set_option maxHeartbeats 1600000

private theorem first : Refines ScaledResidualRecursion.frontier EightGateOuterPurchase.frontier := by
  apply IndependentParentFrontier.filter_paid ScaledResidualRecursion.frontier (fun b d => d%3456=298 ∧ W d ≤ 128*W b)
  intro P inv b outer d check
  let q:=d/3456
  have form : d=EightGateMixedRow.source q := by dsimp [EightGateMixedRow.source,q];omega
  have fit : W d ≤ 128*W b := check.2
  rw [form] at fit ⊢;exact EightGateOuterPurchase.pay inv fit outer

private theorem second : Refines EightGateOuterPurchase.frontier DeepTypedPurchase.frontier := by
  apply IndependentParentFrontier.filter_paid EightGateOuterPurchase.frontier (fun b d => d%3456=298 ∧ W d ≤ DeepTypedWords.gain (d/3456)*W b)
  intro P inv b outer d check
  let q:=d/3456
  have form : d=EightGateMixedRow.source q := by dsimp [EightGateMixedRow.source,q];omega
  have fit : W d ≤ DeepTypedWords.gain q*W b := check.2
  rw [form] at fit ⊢;exact DeepTypedPurchase.pay inv fit outer

private theorem third : Refines DeepTypedPurchase.frontier ThirdTypedPurchase.frontier := by
  apply IndependentParentFrontier.filter_paid DeepTypedPurchase.frontier (fun b d => d%3456=298 ∧ W d ≤ ThirdTypedWords.gain (d/3456)*W b)
  intro P inv b outer d check
  let q:=d/3456
  have form : d=EightGateMixedRow.source q := by dsimp [EightGateMixedRow.source,q];omega
  have fit : W d ≤ ThirdTypedWords.gain q*W b := check.2
  rw [form] at fit ⊢;exact ThirdTypedPurchase.pay inv fit outer

private theorem single : Refines ThirdTypedPurchase.frontier SingleBottomPrice.frontier := by
  apply IndependentParentFrontier.filter_paid ThirdTypedPurchase.frontier (fun b d => d%3456=298 ∧ OneBottomTransport.hit (d/3456) ∧ 81000*OneBottomTransport.G (d/3456)<W b)
  intro P inv b outer d check
  let q:=d/3456
  have form : d=OneBottomTransport.d q := by dsimp [OneBottomTransport.d,q];omega
  have hit : OneBottomTransport.hit q := check.2.1
  have fit : 81000*OneBottomTransport.G q<W b := check.2.2
  rw [form];exact SingleBottomPrice.pay inv hit fit outer

theorem receipts : Refines ScaledResidualRecursion.frontier SingleBottomPrice.frontier :=
  (IndependentParentFrontier.trans (IndependentParentFrontier.trans (IndependentParentFrontier.trans first second) third) single)

def frontier := IndependentParentFrontier.frontier SingleBottomPrice.frontier

theorem keep (b n : ℕ) (mem : n∈ScaledResidualRecursion.frontier b) (row : n%3456≠298) :
    n∈SingleBottomPrice.frontier b := by
  have firstMem : n∈EightGateOuterPurchase.frontier b := mem_filter.mpr ⟨mem,fun h => row h.1⟩
  have secondMem : n∈DeepTypedPurchase.frontier b := mem_filter.mpr ⟨firstMem,fun h => row h.1⟩
  have thirdMem : n∈ThirdTypedPurchase.frontier b := mem_filter.mpr ⟨secondMem,fun h => row h.1⟩
  have singleMem : n∈SingleBottomPrice.frontier b := mem_filter.mpr ⟨thirdMem,fun h => row h.1⟩
  exact singleMem

theorem criterion {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0<n → n%9=1 → Q P n) ↔
    (∀ b, Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) :=
  IndependentParentFrontier.criterion receipts inv

theorem mixed (t : ℕ) : frontier (MixedNamedEvenHelper.B t) ⊂ SingleBottomPrice.frontier (MixedNamedEvenHelper.B t) :=
  IndependentParentStrict.strict keep t

theorem progression (i : ℕ) (large : 2^770 ≤ EveryHeightThreeCut.source i) :
    frontier (EveryHeightThreeCut.source i) ⊂ SingleBottomPrice.frontier (EveryHeightThreeCut.source i) :=
  EveryHeightThreeCut.progression keep i large

theorem score_classes {b : ℕ} (bot : Bottom b) (large : 2^770 ≤ b)
    (hit : ParentBudgetScreen.wins (ParentBudgetCoverage.denominator b) 5 (b%65536)=true) :
    frontier b ⊂ SingleBottomPrice.frontier b :=
  ParentBudgetCoverage.all keep bot large hit

def guarded := IndependentRootGuard.guarded ExactEvenGateCriterion.accepts SingleBottomPrice.frontier

theorem guarded_criterion {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈guarded b,Q P d) :=
  IndependentRootGuard.exact_criterion receipts inv

#print axioms score_classes
#print axioms guarded_criterion
#print axioms receipts
#print axioms criterion
#print axioms mixed
#print axioms progression
end CollatzConjecture.IndependentTypedFrontier
