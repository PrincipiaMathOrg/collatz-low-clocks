import Collatz.Community.Ledger.FundedFullFrontier
import Collatz.Community.Ledger.TernaryReversal33Price
namespace CollatzConjecture.TernaryReversal33Frontier
open Finset TriplingNineStackedThree EvenCoverActualParent IndependentParentFrontier
open TernaryReversal33Price (covers)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
def frontier (b : ℕ) : Finset ℕ := if covers b then ∅ else FundedFullFrontier.frontier b

theorem empty {b : ℕ} (hit : covers b=true) : frontier b=∅ := by simp [frontier,hit]
theorem subset (b : ℕ) : frontier b ⊆ FundedFullFrontier.frontier b := by
  unfold frontier;split <;> simp_all

def frontierOf (g : ℕ → Bool) (b : ℕ) : Finset ℕ :=
  if g b then ∅ else FundedFullFrontier.frontier b

theorem criterionOf {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (g : ℕ→Bool) (pay : ∀ b,Bottom b → TriplingAgreementBelowWith W P b → g b=true → Q P b) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontierOf g b,Q P d) := by
  constructor
  · intro h b bot outer d mem
    apply (FundedFullFrontier.criterion inv).mp h b bot outer d
    unfold frontierOf at mem
    split at mem
    · exact False.elim ((Finset.notMem_empty d) mem)
    exact mem
  intro all
  apply (HeightTwoLargeFrontier.extend MixedCurrentParentUnion.receipts inv g pay).mpr
  intro b bot below d mem
  by_cases hit : g b=true
  · simp [BoundedRepresentativePurchase.guarded,hit] at mem
  have parent : d∈HeightTwoLargeFrontier.frontier b := by
    simpa only [HeightTwoLargeFrontier.frontier,BoundedRepresentativePurchase.guarded,Bool.eq_false_iff.mpr hit,Bool.false_or] using mem
  by_cases paid : d%3456=298 ∧ W d≤FourthWordBook.gain (d/3456)*W b
  · let k:=d/3456
    have shape : d=EightGateMixedRow.source k := by dsimp [k,EightGateMixedRow.source];omega
    have fit : W (EightGateMixedRow.source k)≤FourthWordBook.gain k*W b := shape ▸ paid.2
    rw [shape];exact FourthWordPurchase.pay inv fit below
  apply all b bot below d
  simp only [frontierOf,hit]
  exact mem_filter.mpr ⟨parent,paid⟩
theorem criterion {P : ℕ→Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → Q P n) ↔
    (∀ b,Bottom b → TriplingAgreementBelowWith W P b → ∀ d∈frontier b,Q P d) :=
  criterionOf inv covers (fun b h below hit => TernaryReversal33Price.pay inv b h below hit)
#print axioms criterionOf
#print axioms criterion
end CollatzConjecture.TernaryReversal33Frontier
