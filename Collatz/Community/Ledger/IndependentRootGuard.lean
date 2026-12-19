import Collatz.Community.Ledger.IndependentParentFrontier
import Collatz.Community.Ledger.ExactEvenGateCriterion

namespace CollatzConjecture.IndependentRootGuard
open Function Finset EvenCoverActualParent TriplingNineStackedThree
open IndependentParentFrontier (Menu Q Refines)

def guarded (root : ℕ→Bool) (F : Menu) (b : ℕ) :=
  if root b then ∅ else IndependentParentFrontier.frontier F b

theorem subset (root : ℕ→Bool) (F : Menu) (b : ℕ) :
    guarded root F b ⊆ IndependentParentFrontier.frontier F b := by
  unfold guarded;split
  · exact empty_subset _
  exact Finset.Subset.rfl

/-- A direct parent purchase remains independent of every callback menu and
can be combined with any pointwise typed-exception and interval refinement. -/
theorem criterion {F : Menu} (receipts : Refines ScaledResidualRecursion.frontier F)
    {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (root : ℕ→Bool)
    (paid : ∀ b,Bottom b → TriplingAgreementBelowWith W P b → root b=true → Q P b) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈guarded root F b,Q P d) := by
  constructor
  · intro h b bot outer d mem
    exact (IndependentParentFrontier.criterion receipts inv).mp h b bot outer d ((subset root F b) mem)
  intro h
  apply (SeparateWalletCriterion.criterion inv).mpr
  have discharge (b : ℕ) (bot : Bottom b) (outer : TriplingAgreementBelowWith W P b) : Q P b := by
    by_cases direct : root b=true
    · exact paid b bot outer direct
    apply IndependentParentFrontier.bottom receipts inv bot outer
    intro d mem
    apply h b bot outer
    simpa only [guarded,ite_eq_right direct] using mem
  exact ⟨fun _ _ _ => discharge _ (Or.inl (by omega)),
    fun _ _ _ => discharge _ (Or.inr (Or.inl (by omega))),
    fun _ _ _ => discharge _ (Or.inr (Or.inr (by omega)))⟩

theorem exact_criterion {F : Menu} (receipts : Refines ScaledResidualRecursion.frontier F)
    {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b →
      ∀ d∈guarded ExactEvenGateCriterion.accepts F b,Q P d) :=
  criterion receipts inv _ (fun _ bot outer ok => ExactEvenGateCriterion.paid inv bot outer ok)

#print axioms subset
#print axioms criterion
#print axioms exact_criterion
end CollatzConjecture.IndependentRootGuard
