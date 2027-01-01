import Collatz.Community.Ledger.OneFamilySparseTritEveryParent
import Collatz.Community.Ledger.HeightOneJacobiChargeSeries

namespace CollatzConjecture.OneFamilySparseTritParentCharge
open OneFamilySparseTritEveryParent (buyer)
open HeightOneJacobiChargeSeries (observed atCharge)
open OneFamilyChainEndToEnd (V)
open TriplingOneFamilySparseRequests (Q)

def Hit (R L B : ℕ) : Prop :=
  observed (PowerSeries.coeff B (atCharge (buyer R))) (2^4*3^(2+L))

theorem physical_degree (R L B : ℕ) :
    Hit R L B ↔ ∃ t, B=buyer (R+3^L*t) := by
  unfold Hit
  rw [HeightOneJacobiChargeSeries.observed_iff,HeightOneBuyerCoefficient.selected_iff]
  have same (t : ℕ) : buyer R+2^4*3^(2+L)*t=buyer (R+3^L*t) := by
    dsimp [buyer]; rw [pow_add]; ring
  simp only [same]

/-- One entire original-price physical charge in every prescribed raw ternary parent. -/
theorem original (k r : ℕ) (hr : r<3^k) :
    ∃ R L, k≤L ∧ R<3^L ∧ R%3^k=r ∧ ∀ B, Hit R L B →
      ∀ (P : ℕ → Prop), (∀ x, P x ↔ P (shortcutStep x)) →
      TriplingAgreementBelowWith V P B → Q P B := by
  obtain ⟨R,L,kl,rp,rr,paid⟩ := OneFamilySparseTritEveryParent.original k r hr
  refine ⟨R,L,kl,rp,rr,fun B hit => ?_⟩
  obtain ⟨t,rfl⟩ := (physical_degree R L B).1 hit
  exact paid t

#print axioms physical_degree
#print axioms original
end CollatzConjecture.OneFamilySparseTritParentCharge
