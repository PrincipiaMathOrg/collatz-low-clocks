import Mathlib.Tactic
import Collatz.Community.Ledger.HeightOneSparseFourCharge
import Collatz.Community.Ledger.OneFamilySparsePureBinary

namespace CollatzConjecture.HeightOneSparseSixCharge
open OneFamilySparsePureBinary (buyer35 buyer66 donor)
open HeightOneSparseJacobiOriginal (Accepts)
open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)
private theorem label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ h n : ℕ, P n ↔ P (shortcutStep^[h] n)
  | 0, _ => Iff.rfl
  | h+1, n => by rw [Function.iterate_succ_apply]; exact (inv n).trans (label inv h _)
private theorem low (n : ℕ) : n ≤ V n := by
  unfold V TriplingOneFamilySparseRequests.rank
  split <;> omega
private theorem port {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x y h j : ℕ} (eq : shortcutStep^[h] x=shortcutStep^[j] y) : P x ↔ P y :=
  (label inv h x).trans ((Iff.of_eq (congrArg P eq)).trans (label inv j y).symm)


/-- The one-donor comparison and one affordable lower endpoint give both
individual original labels. Only the lower endpoint requires an interval purchase. -/
theorem both66 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer66 t)) :
    (P (buyer66 t) ↔ P 1) ∧ (P (9*buyer66 t-1) ↔ P 1) := by
  have funded : 196609*donor t ≤ buyer66 t := by unfold donor buyer66; omega
  have anchor := TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below (n := donor t)
    (by unfold donor; omega) (funded.trans (low _))
  have lo := (port inv (OneFamilySparsePureBinary.donor_clocks t).1).trans anchor
  exact ⟨lo,(OneFamilySparsePureBinary.single_paid inv t below).symm.trans lo⟩

def Hits (b : ℕ) : Prop := HeightOneSparseFourCharge.Hits b ∨
  Accepts b (buyer35 0) (2^39*3^2) ∨ Accepts b (buyer66 0) (2^70*3^2)

theorem payment {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (hit : Hits b) (below : TriplingAgreementBelowWith V P b) :
    (P b ↔ P 1) ∧ (P (9*b-1) ↔ P 1) := by
  rcases hit with old | first | second
  · exact HeightOneSparseFourCharge.original_payment inv old below
  · obtain ⟨t,eqn⟩ := (HeightOneSparseJacobiOriginal.actual_membership _ _ 39 2).mp first
    change b=buyer35 t at eqn
    subst b
    exact OneFamilySparsePureBinary.anchor_paid_of_sources OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv t below
  · obtain ⟨t,eqn⟩ := (HeightOneSparseJacobiOriginal.actual_membership _ _ 70 2).mp second
    change b=buyer66 t at eqn
    subst b
    exact both66 inv t below

theorem remaining : StepOn Residual4 ↔ StepOn (fun b => Residual4 b ∧ ¬ Hits b) := by
  constructor
  · intro all P inv b pos src residual below
    exact all P inv b pos src residual.1 below
  · intro outside P inv b pos src residual below
    by_cases hit : Hits b
    · obtain ⟨l,u⟩ := payment inv hit below
      exact l.trans u.symm
    · exact outside P inv b pos src ⟨residual,hit⟩ below

#print axioms both66
#print axioms payment
#print axioms remaining
end CollatzConjecture.HeightOneSparseSixCharge
