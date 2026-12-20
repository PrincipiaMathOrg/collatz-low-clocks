import Collatz.Community.Ledger.OneFamilySparseVariablePrice

namespace CollatzConjecture.OneFamilySparseReturnLeaves
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparseEarlierReturn (b Funded)
open OneFamilySparseVariableReturns (Run physical)
open OneFamilyResidual (StepOn)

/-- Direct input pricing at the actual exit, with the wallet of the starting buyer. -/
theorem at_wallet {n v w : ℕ} (h : Run n v w) (price : 196609*(9*b w-1) ≤ b v) : Funded (b v) := by
  intro B hv P inv below
  have rankB : B≤V B := by unfold V rank;split <;> omega
  have nz : 0<b w := by unfold b;omega
  have lo := interval OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
    inv below nz (show 196609*b w≤V B by omega)
  have hi := interval OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds
    inv below (show 0<9*b w-1 by omega) ((price.trans hv).trans rankB)
  exact (OneFamilySparseReturnWalk.transport (physical h) inv).mpr (lo.trans hi.symm)

def Unsupported (n v w : ℕ) : Prop :=
  n < 15 ∧ (¬∃ z,Run 1 w z) ∧ (n=0 ∨ ¬S (b w)) ∧ b v < 196609*(9*b w-1)

/-- Every remaining comparison is at an exit after at most fourteen original returns.
The original guard and Below are at the original buyer throughout. -/
def AtExits (R : ℕ → Prop) : Prop :=
  ∀ (P : ℕ → Prop), (∀ k,P k ↔ P (shortcutStep k)) →
  ∀ v, S (b v) → R (b v) → TriplingAgreementBelowWith V P (b v) →
  ∀ n w, Run n v w → Unsupported n v w → Q P (b w)

theorem exact_reduction (R : ℕ → Prop) : StepOn R ↔ AtExits R := by
  constructor
  · intro all P inv v src r below n w path _
    exact (OneFamilySparseReturnWalk.transport (physical path) inv).mp
      (all P inv (b v) (by unfold b;omega) src r below)
  · intro exits P inv x pos src r below
    obtain ⟨v,hv⟩ : ∃ v,x=b v := by
      have mod : x%144=10 := by
        obtain ⟨f,_,t,_,filed,admissible,_⟩ := sparse_iff.mp src
        simpa only [filed] using admissible
      exact ⟨x/144,by unfold b;omega⟩
    subst x
    obtain ⟨w,n,path,long|⟨short,dead⟩⟩ := OneFamilySparseVariablePrice.exit_or_length v 15
    · subst n
      exact OneFamilySparseVariableReturns.fifteen path _ le_rfl P inv below
    · by_cases price : 196609*(9*b w-1)≤b v
      · exact at_wallet path price _ le_rfl P inv below
      · by_cases use : n>0 ∧ S (b w)
        · obtain ⟨nz,owned⟩:=use
          obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
          exact OneFamilySparseVariablePrice.issued path owned _ le_rfl P inv below
        · apply (OneFamilySparseReturnWalk.transport (physical path) inv).mpr
          apply exits P inv v src r below n w path
          refine ⟨short,dead,?_,by omega⟩
          by_cases zero : n=0
          · exact Or.inl zero
          · exact Or.inr (fun h => use ⟨by omega,h⟩)

theorem residual : StepOn TriplingFullHorizonResidual.Residual4 ↔ AtExits TriplingFullHorizonResidual.Residual4 :=
  exact_reduction _
#print axioms at_wallet
#print axioms exact_reduction
#print axioms residual
end CollatzConjecture.OneFamilySparseReturnLeaves
