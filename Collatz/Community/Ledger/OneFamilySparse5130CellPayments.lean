import Collatz.Community.Ledger.OneFamilySparse5130Original
import Collatz.Community.Ledger.OneFamilySparse5130Cells

namespace CollatzConjecture.OneFamilySparse5130
open TriplingOneFamilySparseRequests
open OneFamilyChainEndToEnd (V)

/-- The two original discounted comparisons transfer on every lift of each listed cell. -/
theorem cell_paid {r h : ℕ} (mem : (r,h) ∈ cells) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x)) (u : ℕ)
    (below : TriplingAgreementBelowWith V P (B (r+2^h*u))) : Q P (B (r+2^h*u)) := by
  apply ports mem inv u
  apply below (D (r+2^h*u)) (by unfold D; omega) (by unfold D; omega)
  exact uniform_price _

/-- The physical Jacobi coefficient selects one of the verified original-price payments. -/
theorem cell_jacobi_paid {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {b r h : ℕ} (mem : (r,h) ∈ cells)
    (hit : HeightOneSparseJacobiOriginal.Accepts b (B r) (2^(12+h)*3^9))
    (below : TriplingAgreementBelowWith V P b) : Q P b := by
  obtain ⟨u,eqn⟩ := (HeightOneSparseJacobiOriginal.actual_membership _ _ (12+h) 9).mp hit
  have physical : b = B (r+2^h*u) := by
    rw [eqn]
    unfold B
    rw [pow_add]
    norm_num
    ring
  rw [physical] at below ⊢
  exact cell_paid mem inv u below

end CollatzConjecture.OneFamilySparse5130
#print axioms CollatzConjecture.OneFamilySparse5130.cell_jacobi_paid
