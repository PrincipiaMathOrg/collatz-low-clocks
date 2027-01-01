import Collatz.Community.Ledger.OneFamilySparseMixed219
import Collatz.Community.Ledger.Row314CofactorCharge

namespace CollatzConjecture.OneFamilySparseMixed219Charge
open Row314CofactorCharge (reading decode)
open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)

abbrev residue : ℕ := 3947598149459902097155438256733697706671850826478441828893339211
abbrev period : ℕ := 2^101 * 3^145
abbrev Selected (B : ℕ) := reading 10 4 2 residue 101 145 B

/-- The selected cofactor support at its actual physical buyer, including t=0. -/
theorem support (v : ℕ) : Selected (10+144*v) ↔ ∃ t, v = residue+period*t :=
  decode 10 4 2 v residue 101 145

theorem paid (v : ℕ) (sel : Selected (10+144*v)) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (10+144*v)) :
    TriplingOneFamilySparseRequests.Q P (10+144*v) := by
  obtain ⟨j,rfl⟩ := (support v).mp sel
  change TriplingAgreementBelowWith V P (10+144*(residue+period*j)) at below
  rw [← OneFamilySparseMixed219.raw_address] at below ⊢
  obtain ⟨lo,hi⟩ := OneFamilySparseMixed219.paid inv j below
  exact lo.trans hi.symm

/-- Remaining original comparisons can exclude this coefficient-selected progression. -/
theorem remaining_iff : StepOn Residual4 ↔ StepOn (fun B => Residual4 B ∧ ¬Selected B) := by
  constructor
  · intro all P inv b pos sparse h below
    exact all P inv b pos sparse h.1 below
  · intro rest P inv b pos sparse h below
    by_cases sel : Selected b
    · unfold Selected reading Row314CofactorCharge.stride at sel
      rw [HeightOneJacobiChargeSeries.observed_iff, HeightOneBuyerCoefficient.selected_iff] at sel
      obtain ⟨j, hj⟩ := sel
      have hb : b=OneFamilySparseMixed219.buyer j := by
        rw [OneFamilySparseMixed219.raw_address]
        dsimp only [residue] at hj
        omega
      subst b
      obtain ⟨lo,hi⟩ := OneFamilySparseMixed219.paid inv j below
      exact lo.trans hi.symm
    · exact rest P inv b pos sparse ⟨h,sel⟩ below

#print axioms support
#print axioms paid
#print axioms remaining_iff
end CollatzConjecture.OneFamilySparseMixed219Charge
