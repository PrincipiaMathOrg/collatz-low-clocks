import Collatz.Community.Ledger.Row314UnitTritSiblings
import Collatz.Community.Ledger.HeightOneJacobiChargeSeries

set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

namespace CollatzConjecture.Row314UnitTritCharge
open Row314UnitTritSiblings (Chart base stride buyer valid)
open HeightOneJacobiChargeSeries (observed atCharge)

def reading (c : Chart) (b : ℕ) : Prop :=
  observed (PowerSeries.coeff b (atCharge (base c))) (2^6*3^(c.depth+2))

theorem reading_iff (c : Chart) (b : ℕ) : reading c b ↔ ∃ j, b=buyer c j := by
  rw [reading,HeightOneJacobiChargeSeries.observed_iff,
    HeightOneBuyerCoefficient.selected_iff]
  have modulus : 2^6*3^(c.depth+2)=stride c := by unfold stride; rw [pow_add]; ring
  rw [modulus]
  have value (j : ℕ) : base c+stride c*j=buyer c j := by unfold buyer base stride; ring
  simp only [value]

theorem selected_original {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x))
    {b : ℕ} (c : Chart) (ok : valid c=true) (seen : reading c b)
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P b) : ThreeLowPairRank.Q P b := by
  obtain ⟨j,rfl⟩ := (reading_iff c b).mp seen
  exact Row314UnitTritSiblings.original c ok inv j below

theorem extra_selected {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) {b : ℕ}
    (seen : reading Row314UnitTritSiblings.extra b)
    (below : Row314CommonRank.Below Row314CriticalOriginal.old P b) : ThreeLowPairRank.Q P b := by
  obtain ⟨j,hj⟩ := (reading_iff Row314UnitTritSiblings.extra b).mp seen
  rw [hj] at below ⊢
  exact Row314UnitTritSiblings.extra_original inv j below

#print axioms selected_original
#print axioms extra_selected
end CollatzConjecture.Row314UnitTritCharge
