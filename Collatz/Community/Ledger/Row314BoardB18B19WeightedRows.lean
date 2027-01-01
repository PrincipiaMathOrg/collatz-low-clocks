import Collatz.Community.Ledger.Row314BoardB18WeightedRows
import Collatz.Community.Ledger.Row314BoardB19Mixed

namespace CollatzConjecture.Row314BoardB18B19WeightedRows
open Row314BoardB18Remove (Row)
open Row314CommonRank (parent)
open Row314WeightedRepresentatives (EarlierSparse Rows Sparse)
open Row314JointPhysicalCharges (SparsePrior degree_selects)
open Row314CrossedFloorBatchCriterion (Remaining)

/-- Every previously needed doubled Sparse comparison is earlier at the
positive integral weighted Three cutoff on the same physical buyer. -/
theorem prior {M b : ℕ} (pos : 0<M) (earlier : EarlierSparse M b) : SparsePrior b := by
  intro c pc sc cuts cost below
  have funded : b ≤ M*b := Nat.le_mul_of_pos_left b pos
  exact earlier c pc sc cuts (by omega) below

theorem b19 {M : ℕ} (pos : 0<M) : Row M ⟨18,by decide⟩ := by
  intro u degree mark _ earlier
  have addr := (degree_selects ⟨18,by decide⟩ u).mp degree
  change u%524288=93347 at addr
  have spent : SparsePrior (parent (2*u)) := prior pos earlier
  have physical : parent (2*u) = 82+576*u := by unfold parent; omega
  rw [physical] at mark spent
  exact False.elim (Row314BoardB19Mixed.excluded_at addr mark spent)

/-- Sixteen of the original nineteen row indices remain. The old interface
already omits index 15, B18 is 17 and B19 is 18. -/
theorem rows {M : ℕ} (pos : 0<M)
    (rest : ∀ i : Fin 19, i.val≠15 → i.val≠17 → i.val≠18 → Row M i) : Rows M := by
  apply Row314BoardB18WeightedRows.rows pos
  intro i old other
  by_cases eqn : i.val=18
  · have eqIndex : i=⟨18,by decide⟩ := Fin.ext eqn
    subst i
    exact b19 pos
  · exact rest i old other eqn

theorem original_interfaces {M : ℕ} (pos : 0<M)
    (rest : ∀ i : Fin 19, i.val≠15 → i.val≠17 → i.val≠18 → Row M i) (left : Sparse M) :
    Remaining ReachesOne ∧ OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 :=
  Row314WeightedRepresentatives.original_interfaces pos (rows pos rest) left

#print axioms prior
#print axioms original_interfaces
end CollatzConjecture.Row314BoardB18B19WeightedRows
