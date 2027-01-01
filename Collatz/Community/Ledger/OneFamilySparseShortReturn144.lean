import Collatz.Community.Ledger.OneFamilySparse2828PairedCentres
import Collatz.Community.Ledger.Row314CofactorCharge

namespace CollatzConjecture.OneFamilySparseShortReturn144
open OneFamilySparse2828PairedCentres (bits original_line OnLine Valid)
open TriplingOneFamilySparseRequests (Q)
open OneFamilyChainEndToEnd (V)
open Row314CofactorCharge (reading decode)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4096

def residue : ℕ := 120506788243656156560616058432592635501252
def buyer (j : ℕ) := 17352977507086486544728712414293339512180298+144*3^105*j
abbrev Selected (b : ℕ) := reading 10 4 2 residue 0 105 b

theorem address (j : ℕ) : buyer j=10+144*(residue+3^105*j) := by
  unfold buyer residue
  ring

theorem support (v : ℕ) : Selected (10+144*v) ↔ ∃ j, v=residue+3^105*j := by
  have scale : (2^4*3^2 : ℕ) = 144 := by decide
  simpa only [Selected, Row314CofactorCharge.stride, pow_zero, one_mul, scale] using decode 10 4 2 v residue 0 105

/-- Both original Sparse ports at every binary lift of the selected pure ternary class. -/
theorem original (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : TriplingAgreementBelowWith V P (buyer j)) : Q P (buyer j) := by
  exact original_line inv 17352977507086486544728712414293339512180298 (144*3^105) j
    (bits 149 53461744426179849815375899051245292107071487) (bits 151 1510392093102256659720228544049046842842808319) (by decide) below
    (by unfold OnLine Valid; decide +kernel) (by unfold OnLine Valid; decide +kernel)

theorem coefficient_paid (v : ℕ) (sel : Selected (10+144*v)) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (below : TriplingAgreementBelowWith V P (10+144*v)) :
    Q P (10+144*v) := by
  obtain ⟨j,rfl⟩ := (support v).mp sel
  rw [←address] at below ⊢
  exact original j inv below

theorem remaining_iff : StepOn Residual4 ↔ StepOn (fun b => Residual4 b ∧ ¬Selected b) := by
  constructor
  · intro all P inv b pos sparse h below
    exact all P inv b pos sparse h.1 below
  · intro rest P inv b pos sparse h below
    by_cases sel : Selected b
    · unfold Selected reading Row314CofactorCharge.stride at sel
      rw [HeightOneJacobiChargeSeries.observed_iff, HeightOneBuyerCoefficient.selected_iff] at sel
      obtain ⟨j,hj⟩ := sel
      have hb : b=buyer j := by
        rw [address]
        dsimp only [residue] at hj ⊢
        omega
      subst b
      exact original j inv below
    · exact rest P inv b pos sparse ⟨h,sel⟩ below

#print axioms original
#print axioms support
#print axioms coefficient_paid
#print axioms remaining_iff
end CollatzConjecture.OneFamilySparseShortReturn144
